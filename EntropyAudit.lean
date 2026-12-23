import A43.Entropy.Main
import A43.Entropy.FixedTest

/- The theorems of StripEntropy.tex for uniform two-qubit Clifford gates and for
Haar gates: the statement and dependency reports. Run with
`lake env lean EntropyAudit.lean` after `lake build A43.Entropy.Main
A43.Entropy.FixedTest`. The strips and the ensembles of the moment clause are
those of `A43.Thick`, printed by `ThickAudit.lean`. -/

#print A43.Entropy.edges
#print A43.Entropy.Apart
#print A43.Entropy.Pattern
#print A43.Entropy.Uniform
#print A43.Entropy.Op
#print A43.Entropy.gates
#print A43.Entropy.Pattern.circuit
#print A43.Entropy.mean
#print A43.Entropy.haarGates
#print A43.Entropy.mats
#print A43.Entropy.cliffordGates
#print A43.Entropy.GateLaw
#print A43.Entropy.normSum
#print A43.Entropy.lowMass
#print A43.Entropy.Close
#print A43.Entropy.fixedMoment
#print A43.Entropy.freshMoment
#print A43.Entropy.brick
#print A43.Entropy.Data
#print A43.Entropy.amp
#print A43.Entropy.dataLaw
#print A43.Entropy.safe
#print A43.Entropy.stateA
#print A43.Entropy.Suffix
#print A43.Entropy.Suffix.mix
#print A43.Entropy.mixed
#print A43.Entropy.projectedOn
#print A43.Entropy.scroogeOn

#print A43.Typical.UG
#print A43.Typical.haarU
#print A43.Typical.rot
#print A43.Typical.kvec
#print A43.Typical.score
#print A43.Typical.symTr
#print A43.Typical.dsym
#print A43.Typical.bench
#print A43.Typical.Ensemble
#print A43.Typical.Ensemble.state
#print A43.Typical.Ensemble.score
#print A43.Typical.Ensemble.pur
#print A43.Typical.pairConst
#print A43.Typical.varConst
#print A43.Typical.Agree
#print A43.Typical.IsState
#print A43.Typical.unitize
#print A43.Typical.scrooge
#print A43.Typical.outcomeLaw
#print A43.Typical.projected
#print A43.Typical.lift

#check A43.Interface.exists_traces
#check A43.Interface.exists_sparse
#check A43.Entropy.Uniform.mean_image
#check A43.Entropy.sum_twirl_fixed
#check A43.Entropy.twirl_sw
#check A43.Entropy.sum_gain
#check A43.Entropy.sum_loss
#check A43.Entropy.Sched.two_step
#check A43.Entropy.contact
#check A43.Entropy.isolated
#check A43.Entropy.surrounded
#check A43.Entropy.exists_scales
#check A43.Entropy.term_bound
#check A43.Entropy.mean_norm_le
#check A43.Entropy.norm_decay
#check A43.Entropy.low_entropy_le
#check A43.Entropy.exists_uniform
#check A43.Entropy.Pattern.valid
#check A43.Entropy.entropy_tail
#check A43.Entropy.moment_failure
#check A43.Entropy.moment_failure_fixed
#check A43.Entropy.hypotheses_met
#check A43.Entropy.gram_resample
#check A43.Entropy.projectedOn_state
#check A43.Entropy.scroogeOn_state
#check A43.Entropy.mean_pur_le
#check A43.Entropy.typical_test
#check A43.Entropy.typical_subspace
#check A43.Entropy.exists_frame
#check A43.Entropy.entropy_data
#check A43.Entropy.score_projected
#check A43.Entropy.rank_ge
#check A43.Entropy.prescribed_test_fails
#check A43.Typical.integral_entries
#check A43.Typical.integral_score
#check A43.Typical.pair_le
#check A43.Typical.mean_score
#check A43.Typical.variance_le
#check A43.Typical.chebyshev
#check A43.Typical.near_lift
#check A43.Typical.subspace_of_near
#check A43.Typical.scrooge_state
#check A43.Typical.projected_state
#check A43.Typical.most_agree
#check A43.Typical.most_agree_subspace
#check A43.Typical.scrooge_test
#check A43.Typical.score_stab

#print axioms A43.Interface.exists_traces
#print axioms A43.Interface.exists_sparse
#print axioms A43.Entropy.Uniform.mean_image
#print axioms A43.Entropy.sum_twirl_fixed
#print axioms A43.Entropy.twirl_sw
#print axioms A43.Entropy.sum_gain
#print axioms A43.Entropy.sum_loss
#print axioms A43.Entropy.Sched.two_step
#print axioms A43.Entropy.contact
#print axioms A43.Entropy.isolated
#print axioms A43.Entropy.surrounded
#print axioms A43.Entropy.exists_scales
#print axioms A43.Entropy.term_bound
#print axioms A43.Entropy.mean_norm_le
#print axioms A43.Entropy.norm_decay
#print axioms A43.Entropy.low_entropy_le
#print axioms A43.Entropy.exists_uniform
#print axioms A43.Entropy.Pattern.valid
#print axioms A43.Entropy.entropy_tail
#print axioms A43.Entropy.moment_failure
#print axioms A43.Entropy.moment_failure_fixed
#print axioms A43.Entropy.hypotheses_met
#print axioms A43.Entropy.gram_resample
#print axioms A43.Entropy.projectedOn_state
#print axioms A43.Entropy.scroogeOn_state
#print axioms A43.Entropy.mean_pur_le
#print axioms A43.Entropy.typical_test
#print axioms A43.Entropy.typical_subspace
#print axioms A43.Entropy.exists_frame
#print axioms A43.Entropy.entropy_data
#print axioms A43.Entropy.score_projected
#print axioms A43.Entropy.rank_ge
#print axioms A43.Entropy.prescribed_test_fails
#print axioms A43.Typical.integral_entries
#print axioms A43.Typical.integral_score
#print axioms A43.Typical.pair_le
#print axioms A43.Typical.mean_score
#print axioms A43.Typical.variance_le
#print axioms A43.Typical.chebyshev
#print axioms A43.Typical.near_lift
#print axioms A43.Typical.subspace_of_near
#print axioms A43.Typical.scrooge_state
#print axioms A43.Typical.projected_state
#print axioms A43.Typical.most_agree
#print axioms A43.Typical.most_agree_subspace
#print axioms A43.Typical.scrooge_test
#print axioms A43.Typical.score_stab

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
