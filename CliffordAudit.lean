import A43.Clifford.Main

/- The Clifford strip refutation: the model, the statement and dependency
reports. Run with `lake env lean CliffordAudit.lean` after
`lake build A43.Clifford.Main`. -/

/- Pauli operators and Clifford gates. -/
#print A43.Clifford.sigma
#print A43.Clifford.pauli
#print A43.Clifford.pauli2
#print A43.Clifford.CliffordMat
#print A43.Circuit.Gate.clifford
#print A43.Strip.Valid

/- The projected ensemble and the stabilizer Scrooge ensemble (Liu et al.,
Definition 3). -/
#print A43.Clifford.kpow
#print A43.Clifford.moment
#print A43.Clifford.ensembleMoment
#print A43.Clifford.DiscreteM
#print A43.Clifford.IsStab
#print A43.Clifford.stabStates
#print A43.Clifford.accepted
#print A43.Clifford.output
#print A43.Clifford.scrooge

/- Strips and the backward light cone. -/
#print A43.Strip.A
#print A43.Strip.B
#print A43.Strip.C
#print A43.Strip.past
#print A43.Strip.inCone
#print A43.Strip.Resample
#print A43.Strip.branchOf

/- The two conventions of the conjecture. -/
#print A43.Strip.Obs
#print A43.Strip.Good
#print A43.Strip.fixedMass
#print A43.Strip.freshMass
#print A43.Strip.fixedAt
#print A43.Strip.freshAt
#print A43.Strip.fixedClaim
#print A43.Strip.freshClaim

/- Real Clifford gates satisfy the hypothesis `Valid`. -/
#print A43.Clifford.generators
#check A43.Clifford.cliffordMat_of_mem_closure
#check A43.Circuit.Gate.clifford_of_closure
#check A43.Strip.valid_of_generators

#check A43.Strip.strips
#check A43.Clifford.test_posSemidef
#check A43.Clifford.scrooge_test
#check A43.Strip.gap
#check A43.Strip.sweep
#check A43.Strip.fixedAt_freshAt
#check A43.Strip.not_freshAt
#check A43.Strip.not_fixedAt
#check A43.Strip.refutation
#print A43.Strip.tests
#check A43.Strip.uniform_failure
#check A43.Strip.refutation_every_depth

#print axioms A43.Strip.strips
#print axioms A43.Clifford.test_posSemidef
#print axioms A43.Clifford.scrooge_test
#print axioms A43.Strip.weight_resample
#print axioms A43.Strip.gap
#print axioms A43.Strip.entropy_le
#print axioms A43.Strip.sweep
#print axioms A43.Strip.per_outcome
#print axioms A43.Strip.fixedAt_freshAt
#print axioms A43.Strip.not_freshAt
#print axioms A43.Strip.not_fixedAt
#print axioms A43.Strip.refutation
#print axioms A43.Strip.count_bound
#print axioms A43.Strip.uniform_failure
#print axioms A43.Strip.refutation_every_depth
#print axioms A43.Clifford.cliffordMat_of_mem_closure
#print axioms A43.Strip.valid_of_generators

/- Scan every declaration of every project module in the import closure,
including private and generated helpers. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut nMods := 0
  let mut nDecls := 0
  for mod in env.header.modules, data in env.header.moduleData do
    unless (`A43).isPrefixOf mod.module do continue
    IO.println s!"auditing {mod.module}"
    nMods := nMods + 1
    for n in data.constNames, ci in data.constants do
      nDecls := nDecls + 1
      if let .axiomInfo _ := ci then throwError "New axiom {n}"
      for a in ← collectAxioms n do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
          throwError "{n} depends on {a}"
  if nMods == 0 || nDecls == 0 then throwError "Empty audit"
  IO.println s!"Checked {nDecls} declarations in {nMods} modules."
