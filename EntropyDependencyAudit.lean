import Lean

/- Run with `lake env lean --run EntropyDependencyAudit.lean` after
`lake build A43.Entropy.Main A43.Entropy.FixedTest`. The same checks as
`CliffordDependencyAudit.lean` for the min-entropy theorem, the failure of the
moment clause and the theorems on typical and prescribed tests: the axioms of
the dependency closure, the model it reaches, and a replay of the whole closure
in an empty kernel. -/

open Lean

namespace EntropyDependencyAudit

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
  `A43.Entropy.Pattern, `A43.Entropy.Pattern.circuit, `A43.Entropy.gates, `A43.Entropy.gate,
  `A43.Entropy.edges, `A43.Entropy.Apart, `A43.Entropy.Uniform, `A43.Entropy.mean,
  `A43.Entropy.Close, `A43.Entropy.freshMoment, `A43.Entropy.lowMass, `A43.Entropy.normSum,
  `A43.Thick.Shape, `A43.Thick.A, `A43.Thick.B, `A43.Thick.C, `A43.Thick.branchOf,
  `A43.Strip.Valid, `A43.Strip.Resample, `A43.Strip.inCone, `A43.Strip.past,
  `A43.Circuit.Gate.clifford, `A43.Clifford.CliffordMat, `A43.Clifford.pauli2,
  `A43.Clifford.scrooge, `A43.Clifford.accepted, `A43.Clifford.output,
  `A43.Clifford.stabStates, `A43.Clifford.IsStab, `A43.Clifford.DiscreteM,
  `A43.Clifford.ensembleMoment, `A43.Clifford.moment, `A43.Clifford.kpow,
  `A43.Born.prob, `A43.Born.column, `A43.Circuit.evolve, `A43.Circuit.branch,
  `A43.Circuit.vacuum, `A43.Circuit.Layer, `A43.weight, `A43.background, `A43.minEntropy]

/-- The theorems on typical tests must reach both gate laws, the joint law of the
gates and the outcome, both ensembles and the rotated scores. -/
def requiredTypical : Array Name := #[
  `A43.Entropy.GateLaw, `A43.Entropy.haarGates, `A43.Entropy.cliffordGates,
  `A43.Entropy.Pattern.circuit, `A43.Entropy.Uniform, `A43.Entropy.dataLaw, `A43.Entropy.amp,
  `A43.Entropy.stateA, `A43.Entropy.Suffix.mix, `A43.Entropy.Pattern.inner,
  `A43.Entropy.projectedOn, `A43.Entropy.scroogeOn, `A43.Typical.Ensemble.score,
  `A43.Typical.Ensemble.state, `A43.Typical.scrooge, `A43.Typical.projected,
  `A43.Typical.outcomeLaw, `A43.Typical.rot, `A43.Typical.score, `A43.Typical.haarU,
  `A43.Typical.Agree, `A43.Typical.varConst, `A43.Thick.branchOf, `A43.Circuit.evolve,
  `A43.Circuit.vacuum, `A43.weight, `A43.background]

def audit : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `A43.Entropy.Main}, {module := `A43.Entropy.FixedTest}] {}
    (trustLevel := 0) (loadExts := false)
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
    `A43.Entropy.entropy_tail, `A43.Entropy.moment_failure, `A43.Entropy.moment_failure_fixed,
    `A43.Entropy.hypotheses_met, `A43.Entropy.entropy_data, `A43.Entropy.typical_test,
    `A43.Entropy.typical_subspace, `A43.Entropy.exists_frame, `A43.Entropy.prescribed_test_fails]
  for n in endpoints do
    let .thmInfo _ ← lookup k n | fail s!"Expected a theorem at {n}"
    summarize (toString n) (← scan k #[n])
  let ds ← scan k #[`A43.Entropy.moment_failure]
  for a in required do
    unless ds.contains a do fail s!"The theorem does not reach {a}"
  IO.println s!"The moment theorem reaches all {required.size} model declarations."
  for n in #[`A43.Entropy.typical_test, `A43.Entropy.typical_subspace] do
    let ds ← scan k #[n]
    for a in requiredTypical do
      unless ds.contains a do fail s!"{n} does not reach {a}"
  IO.println s!"The typical-test theorems reach all {requiredTypical.size} model declarations."
  let ds ← scan k endpoints
  (← IO.getStdout).flush
  replayChecked ds

end EntropyDependencyAudit

def main : IO Unit := EntropyDependencyAudit.audit
