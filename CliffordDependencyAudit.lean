import Lean

/- Run with `lake env lean --run CliffordDependencyAudit.lean` after
`lake build A43.Clifford.Main`. Loads the kernel data of the Clifford strip
refutation without extensions, checks the axioms of its dependency closure,
checks that the statement reaches the model it claims to, and replays the
whole closure in an empty kernel. Separate from `CliffordAudit.lean`. -/

open Lean

namespace CliffordDependencyAudit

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

/-- The statement must reach the model: the projected ensemble, the
stabilizer Scrooge sampler, the Clifford gates, the light cone, the strips,
the Born weights and the min-entropy. -/
def required : Array Name := #[
  `A43.Strip.fixedClaim, `A43.Strip.freshClaim, `A43.Strip.fixedAt, `A43.Strip.freshAt,
  `A43.Strip.Good, `A43.Strip.fixedMass, `A43.Strip.freshMass, `A43.Strip.Obs,
  `A43.Strip.Valid, `A43.Strip.Resample, `A43.Strip.inCone, `A43.Strip.past,
  `A43.Strip.A, `A43.Strip.B, `A43.Strip.C, `A43.Strip.branchOf,
  `A43.Circuit.Gate.clifford, `A43.Clifford.CliffordMat, `A43.Clifford.pauli2,
  `A43.Clifford.scrooge, `A43.Clifford.accepted, `A43.Clifford.output,
  `A43.Clifford.stabStates, `A43.Clifford.IsStab, `A43.Clifford.DiscreteM,
  `A43.Clifford.ensembleMoment, `A43.Clifford.moment, `A43.Clifford.kpow,
  `A43.Born.prob, `A43.Born.column, `A43.Circuit.evolve, `A43.Circuit.branch,
  `A43.Circuit.Layer, `A43.weight, `A43.background, `A43.minEntropy, `A43.boundary]

def audit : IO Unit := do
  initSearchPath (← findSysroot)
  let root := `A43.Clifford.Main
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
  let endpoints := #[`A43.Strip.refutation, `A43.Strip.not_freshAt, `A43.Strip.not_fixedAt,
    `A43.Strip.fixedAt_freshAt, `A43.Clifford.scrooge_test, `A43.Strip.gap, `A43.Strip.sweep,
    `A43.Strip.valid_of_generators, `A43.Strip.uniform_failure, `A43.Strip.refutation_every_depth]
  for n in endpoints do
    let .thmInfo _ ← lookup k n | fail s!"Expected a theorem at {n}"
    summarize (toString n) (← scan k #[n])
  let ds ← scan k #[`A43.Strip.refutation]
  for a in required do
    unless ds.contains a do fail s!"The refutation does not reach {a}"
  IO.println s!"The refutation reaches all {required.size} model declarations."
  -- The manuscript may also cite the check that real Clifford gates are `Valid`.
  let ds ← scan k #[`A43.Strip.refutation, `A43.Strip.refutation_every_depth,
    `A43.Strip.uniform_failure, `A43.Strip.valid_of_generators]
  let paper ← IO.FS.readFile "CliffordStrips.tex"
  let mut cites := 0
  for rest in (paper.splitOn "\\checked{").drop 1 do
    let name := ((rest.splitOn "}").headD "").toName
    unless ds.contains name do fail s!"Manuscript reference outside the checked proofs: {name}"
    cites := cites + 1
  if cites == 0 then fail "No Lean references found in CliffordStrips.tex"
  IO.println s!"Checked {cites} references in CliffordStrips.tex against the dependency graph."
  (← IO.getStdout).flush
  replayChecked ds

end CliffordDependencyAudit

def main : IO Unit := CliffordDependencyAudit.audit
