import A43.Thick.Main

/- The refutation on strips of any height: the statement and dependency
reports. Run with `lake env lean ThickAudit.lean` after
`lake build A43.Thick.Main`. The gates, the ensembles and the light cone are
those of `A43.Clifford`, printed by `CliffordAudit.lean`. -/

#print A43.Thick.Shape
#print A43.Thick.A
#print A43.Thick.B
#print A43.Thick.C
#print A43.Thick.branchOf
#print A43.Thick.Obs
#print A43.Thick.Good
#print A43.Thick.fixedMass
#print A43.Thick.freshMass
#print A43.Thick.fixedAt
#print A43.Thick.freshAt
#print A43.Thick.proportional
#print A43.Thick.fixedClaim
#print A43.Thick.freshClaim
#print A43.Thick.thin
#print A43.Thick.P
#print A43.Thick.Q

#check A43.Thick.strips
#check A43.Thick.evolve_split
#check A43.Thick.V_cross
#check A43.Thick.Rest_cross
#check A43.Thick.gap
#check A43.Thick.sweep
#check A43.Thick.big_eventually
#check A43.Thick.count_bound
#check A43.Thick.fixedAt_freshAt
#check A43.Thick.per_outcome
#check A43.Thick.uniform_failure
#check A43.Thick.refutation_family
#check A43.Thick.proportional_strips
#check A43.Thick.refutation_proportional
#check A43.Thick.refutation_sixteenth
#check A43.Thick.refutation_every_depth
#check A43.Thick.refutation
#check A43.Thick.thin_per_outcome
#check A43.Thick.thin_refutation_every_depth

#print axioms A43.Thick.strips
#print axioms A43.Thick.evolve_split
#print axioms A43.Thick.V_cross
#print axioms A43.Thick.Rest_cross
#print axioms A43.Thick.gap
#print axioms A43.Thick.sweep
#print axioms A43.Thick.big_eventually
#print axioms A43.Thick.count_bound
#print axioms A43.Thick.fixedAt_freshAt
#print axioms A43.Thick.per_outcome
#print axioms A43.Thick.uniform_failure
#print axioms A43.Thick.refutation_family
#print axioms A43.Thick.proportional_strips
#print axioms A43.Thick.refutation_proportional
#print axioms A43.Thick.refutation_sixteenth
#print axioms A43.Thick.refutation_every_depth
#print axioms A43.Thick.refutation
#print axioms A43.Thick.thin_per_outcome
#print axioms A43.Thick.thin_refutation_every_depth

/- The special cases have exactly the types of the published theorems. -/
example : type_of% @A43.Thick.thin_per_outcome = type_of% @A43.Strip.per_outcome := rfl
example : type_of% @A43.Thick.thin_refutation_every_depth =
    type_of% @A43.Strip.refutation_every_depth := rfl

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
