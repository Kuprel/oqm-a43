import Lean

/- Run with `lake env lean --run BuffersDependencyAudit.lean` after
`lake build A43.Buffers.TwoBuffers`. The same checks as
`ThickDependencyAudit.lean` for the algebra of TwoBuffers.tex: the axioms of
its dependency closure, the objects it reaches, the Lean names cited in the
paper, and a replay of the whole closure in an empty kernel. -/

open Lean

namespace BuffersDependencyAudit

abbrev Decls := Std.HashMap Name ConstantInfo

def allowed := #[`propext, `Classical.choice, `Quot.sound]

def fail {α : Type} (s : String) : IO α := throw <| IO.userError s

def lookup (env : Kernel.Environment) (n : Name) : IO ConstantInfo := do
  let some ci := env.find? n | fail s!"Missing declaration {n}"
  unless ci.name == n do fail s!"Name mismatch on {n}"
  return ci

/-- Compare against a separate, clean import of Lean's Init. -/
def verifyFoundations (k : Kernel.Environment) : IO Unit := do
  let init ← importModules #[{module := `Init}] {} (trustLevel := 0) (loadExts := false)
  for n in allowed do
    let .axiomInfo original ← lookup init.toKernelEnv n | fail s!"Missing Init axiom {n}"
    let .axiomInfo used ← lookup k n | fail s!"Expected axiom {n}"
    unless original.levelParams == used.levelParams && original.type == used.type &&
        !used.isUnsafe do fail s!"Axiom type or universe parameters differ for {n}"
    IO.println s!"Init declaration matches {n}"

/-- Types and values, including theorem proofs and opaque bodies, together
with all mutual inductive types and constructors. -/
def scan (k : Kernel.Environment) (roots : Array Name) : IO Decls := do
  let mut found : Decls := {}
  let mut todo := roots.toList
  repeat
    let n :: rest := todo | break
    todo := rest
    if found.contains n then continue
    let ci ← lookup k n
    found := found.insert n ci
    if let .axiomInfo _ := ci then
      unless allowed.contains n do fail s!"Unapproved axiom {n}"
    if ci.isUnsafe || ci.isPartial then fail s!"Unsafe or partial dependency {n}"
    for dep in ci.type.getUsedConstants do
      unless found.contains dep do todo := dep :: todo
    if let some value := ci.value? (allowOpaque := true) then
      for dep in value.getUsedConstants do
        unless found.contains dep do todo := dep :: todo
    match ci with
    | .inductInfo v =>
      for dep in v.all ++ v.ctors do
        unless found.contains dep do todo := dep :: todo
    | .ctorInfo v =>
      unless found.contains v.induct do todo := v.induct :: todo
    | .recInfo v =>
      for dep in v.all do
        unless found.contains dep do todo := dep :: todo
      for r in v.rules do
        for dep in r.rhs.getUsedConstants do
          unless found.contains dep do todo := dep :: todo
    | _ => pure ()
  return found

def summarize (label : String) (ds : Decls) : IO Unit := do
  let mut axs : Array Name := #[]
  let mut thms := 0
  let mut defs := 0
  for (n, ci) in ds do
    match ci with
    | .axiomInfo _ => axs := axs.push n
    | .thmInfo _ => thms := thms + 1
    | .defnInfo _ => defs := defs + 1
    | _ => pure ()
  IO.println s!"{label}: {ds.size} reachable constants, {thms} theorems, {defs} definitions"
  IO.println s!"  Axioms: {axs.qsort Name.lt}"
  unless axs.size == allowed.size && allowed.all (fun n => axs.contains n) do
    fail s!"Unexpected axiom set for {label}"

/-- Replay the declarations with no preloaded library at all, and check that
every type and body survives unchanged. -/
def replayChecked (ds : Decls) : IO Unit := do
  let initial ← mkEmptyEnvironment 0
  unless initial.toKernelEnv.constants.fold (fun _ _ _ => false) true do fail "Nonempty initial kernel"
  IO.println "Replaying in an empty kernel, trust level 0"
  (← IO.getStdout).flush
  let out ← initial.replay ds
  let k := out.toKernelEnv
  let replayAxioms := k.constants.fold (fun axs _ ci => match ci with
    | .axiomInfo v => axs.push v.name
    | _ => axs) (#[] : Array Name)
  unless replayAxioms.size == allowed.size && allowed.all (fun n => replayAxioms.contains n) do
    fail s!"Unexpected axioms after replay {replayAxioms}"
  IO.println s!"All axioms in the resulting kernel: {replayAxioms.qsort Name.lt}"
  let mut checked := 0
  for (n, ci) in ds do
    let verified ← lookup k n
    unless ci.type == verified.type && ci.levelParams == verified.levelParams &&
        ci.value? (allowOpaque := true) == verified.value? (allowOpaque := true) do
      fail s!"Different type or body after replay at {n}"
    checked := checked + 1
  IO.println s!"Replay verified every one of {checked} declarations."

/-- The separation theorem must reach the objects it is about: the fixed
forms on copies, the encoded pair, the exchange of the first subsystem, the
product condition, the minor and the score of a positive observable. -/
def required : Array Name := #[
  `A43.TwoBuffers.Form, `A43.TwoBuffers.evalCopies, `A43.TwoBuffers.Encoding,
  `A43.TwoBuffers.pair, `A43.TwoBuffers.exchange, `A43.TwoBuffers.splits,
  `A43.TwoBuffers.minor, `A43.TwoBuffers.score, `A43.TwoBuffers.ket]

def audit : IO Unit := do
  initSearchPath (← findSysroot)
  let root := `A43.Buffers.TwoBuffers
  let env ← importModules #[{module := root}] {} (trustLevel := 0) (loadExts := false)
  let k := env.toKernelEnv
  IO.println s!"Lean {Lean.versionString}"
  verifyFoundations k
  let mut modules := 0
  let mut decls := 0
  for m in env.header.modules, md in env.header.moduleData do
    unless (`A43).isPrefixOf m.module do continue
    modules := modules + 1
    unless md.constNames.size == md.constants.size do fail s!"Module size mismatch {m.module}"
    for n in md.constNames, ci in md.constants do
      unless n == ci.name do fail s!"Module name mismatch at {n}"
      if let .axiomInfo _ := ci then fail s!"Project axiom {n}"
      if ci.isUnsafe then fail s!"Unexpected unsafe declaration {n}"
      decls := decls + 1
  IO.println s!"Project modules in the closure: {modules}, declarations: {decls}"
  let endpoints := #[
    `A43.TwoBuffers.Form.constant,
    `A43.TwoBuffers.Form.coord,
    `A43.TwoBuffers.Form.sub,
    `A43.TwoBuffers.Form.mul,
    `A43.TwoBuffers.Form.finite_sum,
    `A43.TwoBuffers.Form.finite_prod,
    `A43.TwoBuffers.Form.linear,
    `A43.TwoBuffers.Form.prod_linears,
    `A43.TwoBuffers.select_det,
    `A43.TwoBuffers.parallel_minors,
    `A43.TwoBuffers.factor_diagonal,
    `A43.TwoBuffers.reference_minors,
    `A43.TwoBuffers.alternate_form,
    `A43.TwoBuffers.product_exchange,
    `A43.TwoBuffers.entangled_exchange,
    `A43.TwoBuffers.minor_product,
    `A43.TwoBuffers.minor_entangled,
    `A43.TwoBuffers.fixed_witness,
    `A43.TwoBuffers.observable,
    `A43.TwoBuffers.positive_mean,
    `A43.TwoBuffers.separation]
  for n in endpoints do
    let .thmInfo _ ← lookup k n | fail s!"Expected a theorem at {n}"
    summarize (toString n) (← scan k #[n])
  let ds ← scan k #[`A43.TwoBuffers.separation]
  for a in required do
    unless ds.contains a do fail s!"The separation theorem does not reach {a}"
  IO.println s!"The separation theorem reaches all {required.size} declarations."
  let ds ← scan k endpoints
  let paper ← IO.FS.readFile "TwoBuffers.tex"
  let mut cites := 0
  for rest in (paper.splitOn "\\checked{").drop 1 do
    let name := ((rest.splitOn "}").headD "").toName
    unless ds.contains name do fail s!"Manuscript reference outside the checked proofs: {name}"
    cites := cites + 1
  if cites == 0 then fail "No Lean references found in TwoBuffers.tex"
  IO.println s!"Checked {cites} references in TwoBuffers.tex against the dependency graph."
  (← IO.getStdout).flush
  replayChecked ds

end BuffersDependencyAudit

def main : IO Unit := BuffersDependencyAudit.audit
