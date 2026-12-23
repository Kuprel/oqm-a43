import A43.Buffers.TwoBuffers

/- The algebra of the two-buffer obstruction in TwoBuffers.tex: statements and
dependency reports. Run with `lake env lean BuffersAudit.lean` after
`lake build A43.Buffers.TwoBuffers`. The geometry, the genericity arguments and
the construction of the corrected exchange are in the paper; their output is
the hypothesis `A43.TwoBuffers.Encoding`. -/

#print A43.TwoBuffers.Form
#print A43.TwoBuffers.Encoding
#print A43.TwoBuffers.exchange
#print A43.TwoBuffers.splits
#print A43.TwoBuffers.score

#check @A43.TwoBuffers.reference_minors
#check @A43.TwoBuffers.alternate_form
#check @A43.TwoBuffers.separation

#print axioms A43.TwoBuffers.Form.constant
#print axioms A43.TwoBuffers.Form.coord
#print axioms A43.TwoBuffers.Form.sub
#print axioms A43.TwoBuffers.Form.mul
#print axioms A43.TwoBuffers.Form.finite_sum
#print axioms A43.TwoBuffers.Form.finite_prod
#print axioms A43.TwoBuffers.Form.linear
#print axioms A43.TwoBuffers.Form.prod_linears
#print axioms A43.TwoBuffers.select_det
#print axioms A43.TwoBuffers.parallel_minors
#print axioms A43.TwoBuffers.factor_diagonal
#print axioms A43.TwoBuffers.reference_minors
#print axioms A43.TwoBuffers.alternate_form
#print axioms A43.TwoBuffers.product_exchange
#print axioms A43.TwoBuffers.entangled_exchange
#print axioms A43.TwoBuffers.minor_product
#print axioms A43.TwoBuffers.minor_entangled
#print axioms A43.TwoBuffers.fixed_witness
#print axioms A43.TwoBuffers.observable
#print axioms A43.TwoBuffers.positive_mean
#print axioms A43.TwoBuffers.separation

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
