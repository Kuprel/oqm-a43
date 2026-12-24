import A43

/- Display the model, statements and dependency reports for the main steps. -/
#print A43.weight
#print A43.background
#print A43.minEntropy
#print A43.branch
#print A43.gridDist
#print A43.boundary
#print A43.square
#print A43.A
#print A43.B
#print A43.C
#print A43.admissible
#print A43.scale
#print A43.errorBound
#print A43.success
#print A43.relaxedClaim

#check A43.weight_eq
#check A43.background_apply
#check A43.background_trace
#check A43.background_psd
#check A43.entropy_le_qubits
#check A43.admissible_of_two_le
#check A43.boundary_lower
#check A43.scale_eq
#check A43.error_tends_to_zero
#check A43.counterexample
#check A43.refutation

#print axioms A43.weight_eq
#print axioms A43.background_apply
#print axioms A43.background_trace
#print axioms A43.background_psd
#print axioms A43.entropy_le_qubits
#print axioms A43.admissible_of_two_le
#print axioms A43.boundary_lower
#print axioms A43.scale_eq
#print axioms A43.error_tends_to_zero
#print axioms A43.counterexample
#print axioms A43.refutation

/- The equal-interface follow-up to issue 143. -/
#print A43.Circuit.Gate
#print A43.Circuit.put
#print A43.Circuit.Gate.act
#print A43.Circuit.paste
#print A43.Circuit.Split
#print A43.Circuit.vacuum
#print A43.Circuit.Gate.touches
#print A43.Circuit.Gate.crosses
#print A43.Circuit.run
#print A43.Circuit.Layer
#print A43.Circuit.evolve
#print A43.Circuit.pin
#print A43.Circuit.branch
#print A43.Circuit.touched
#print A43.Comb.L
#print A43.Comb.R
#print A43.Comb.A
#print A43.Comb.B
#print A43.Comb.C
#print A43.Comb.face
#print A43.Comb.Connected
#print A43.Comb.admissible
#print A43.Comb.scale
#print A43.Comb.M
#print A43.Comb.errorBound
#print A43.Comb.success
#print A43.Comb.relaxedClaim

#check A43.trace_le_rank_mul_norm
#check A43.entropy_le_of_rank
#check A43.Circuit.Split.cross
#check A43.Circuit.Split.inside
#check A43.Circuit.Layer.crossings_le
#check A43.Circuit.Split.evolve
#check A43.Circuit.Split.branch_rank
#check A43.Circuit.entropy_cut
#check A43.Circuit.entropy_other_boundary
#check A43.Circuit.entropy_touched
#check A43.Comb.boundary_A
#check A43.Comb.boundary_R
#check A43.Comb.interfaces
#check A43.Comb.admissible_of_three_le
#check A43.Comb.scale_eq
#check A43.Comb.entropy_bound
#check A43.Comb.error_tends_to_zero
#check A43.Comb.success_empty
#check A43.Comb.counterexample
#check A43.Comb.refutation

#print axioms A43.trace_le_rank_mul_norm
#print axioms A43.entropy_le_of_rank
#print axioms A43.Circuit.Split.cross
#print axioms A43.Circuit.Split.inside
#print axioms A43.Circuit.Layer.crossings_le
#print axioms A43.Circuit.Split.evolve
#print axioms A43.Circuit.Split.branch_rank
#print axioms A43.Circuit.entropy_cut
#print axioms A43.Circuit.entropy_other_boundary
#print axioms A43.Circuit.entropy_touched
#print axioms A43.Comb.boundary_A
#print axioms A43.Comb.boundary_R
#print axioms A43.Comb.interfaces
#print axioms A43.Comb.admissible_of_three_le
#print axioms A43.Comb.scale_eq
#print axioms A43.Comb.entropy_bound
#print axioms A43.Comb.error_tends_to_zero
#print axioms A43.Comb.success_empty
#print axioms A43.Comb.counterexample
#print axioms A43.Comb.refutation

/- Coefficient-matrix and rate estimates for the square example. -/
#print A43.Tail.SmallStep
#print A43.Tail.History
#print A43.Tail.radius
#print A43.Tail.failure
#print A43.Tail.floorBound

#check A43.Tail.psd_norm_le_trace
#check A43.Tail.failure_lower
#check A43.Tail.column_blocks
#check A43.Tail.SmallStep.norm_lower
#check A43.Tail.History.norm_lower
#check A43.Tail.radius_pos
#check A43.Tail.History.square_lower
#check A43.Tail.rare_failure
#check A43.Tail.joint_lower
#check A43.Tail.beats_error

#print axioms A43.Tail.psd_norm_le_trace
#print axioms A43.Tail.failure_lower
#print axioms A43.Tail.column_blocks
#print axioms A43.Tail.SmallStep.norm_lower
#print axioms A43.Tail.History.norm_lower
#print axioms A43.Tail.radius_pos
#print axioms A43.Tail.History.square_lower
#print axioms A43.Tail.rare_failure
#print axioms A43.Tail.joint_lower
#print axioms A43.Tail.beats_error

/- Four-copy observable, logical-code benchmark and the two Clifford examples. -/
#print A43.Four.Frame
#print A43.Four.pauli
#print A43.Four.fourth
#print A43.Four.Frame.test
#print A43.Four.Frame.Discrete
#print A43.Four.left
#print A43.Four.right
#print A43.Four.purity
#print A43.Four.Second
#print A43.Four.score
#print A43.Four.coeff
#print A43.Four.cov
#print A43.Four.Symmetry
#print A43.Four.ratio
#print A43.Four.initial

#check A43.Four.Frame.square
#check A43.Four.Frame.positive
#check A43.Four.Frame.readout
#check A43.Four.score_eq
#check A43.Four.Second.mean_purity
#check A43.Four.benchmark
#check A43.Four.purity_tensor
#check A43.Four.purity_encode
#check A43.Four.Second.encode
#check A43.Four.constant_score
#check A43.Four.Symmetry.off
#check A43.Four.Symmetry.diag
#check A43.Four.Symmetry.logical
#check A43.Four.strip_benchmark
#check A43.Four.ratio_le
#check A43.Four.one_active
#check A43.Four.joint_condition
#check A43.Four.half
#check A43.Four.boundary_initial
#check A43.Four.rank_initial
#check A43.Four.balance
#check A43.Four.score_gap
#check A43.Four.sweep
#check A43.Four.fixed_test

#print axioms A43.Four.Frame.square
#print axioms A43.Four.Frame.positive
#print axioms A43.Four.Frame.readout
#print axioms A43.Four.score_eq
#print axioms A43.Four.Second.mean_purity
#print axioms A43.Four.benchmark
#print axioms A43.Four.purity_tensor
#print axioms A43.Four.purity_encode
#print axioms A43.Four.Second.encode
#print axioms A43.Four.constant_score
#print axioms A43.Four.Symmetry.off
#print axioms A43.Four.Symmetry.diag
#print axioms A43.Four.Symmetry.logical
#print axioms A43.Four.strip_benchmark
#print axioms A43.Four.ratio_le
#print axioms A43.Four.one_active
#print axioms A43.Four.joint_condition
#print axioms A43.Four.half
#print axioms A43.Four.boundary_initial
#print axioms A43.Four.rank_initial
#print axioms A43.Four.balance
#print axioms A43.Four.score_gap
#print axioms A43.Four.sweep
#print axioms A43.Four.fixed_test

#print A43.Born.column
#print A43.Born.prob
#print A43.Born.average
#print A43.Circuit.unitaryLayers
#print A43.Catalogue.branch
#print A43.Catalogue.successMass
#print A43.Catalogue.sizeA
#print A43.Catalogue.smaller
#print A43.Catalogue.thresholdWith
#print A43.Catalogue.thresholdClaim
#print A43.Catalogue.eqFive

/- Changing the cut at each matching and counting a measured separator. -/
#print A43.Circuit.Uncrossed
#print A43.Circuit.Matching
#print A43.Circuit.Respects
#print A43.Circuit.layers
#print A43.Circuit.Separated
#print A43.Comb.inner
#print A43.Comb.outer

#check A43.Born.prob_sum
#check A43.Born.pure_column
#check A43.Born.average_eq
#check A43.Born.column_unitary
#check A43.Circuit.sum_branches
#check A43.Circuit.Gate.mass_act
#check A43.Circuit.mass_evolve
#check A43.Circuit.born_normalization
#check A43.Catalogue.normalized
#check A43.Catalogue.same_size
#check A43.Catalogue.zero_mass
#check A43.Catalogue.zero_probability
#check A43.Catalogue.failure_one
#check A43.Catalogue.eqFive.limit
#check A43.Catalogue.no_threshold
#check A43.Catalogue.refutation
#check A43.Catalogue.equation_five
#check A43.entropy_le_log_of_rank
#check A43.entropy_le_log_rank
#check A43.Circuit.Split.move
#check A43.Circuit.exists_closed_cut
#check A43.Circuit.Split.transfer
#check A43.Circuit.Split.closed_run
#check A43.Circuit.Split.follow
#check A43.Circuit.moving_split
#check A43.Circuit.rank_separator
#check A43.Circuit.entropy_separator
#check A43.Circuit.entropy_terminal
#check A43.Circuit.entropy_crossings
#check A43.Circuit.layers_eq
#check A43.Circuit.grid_separated
#check A43.Circuit.entropy_grid_separator
#check A43.Circuit.entropy_moving_cut
#check A43.Comb.inner_subset
#check A43.Comb.A_inner
#check A43.Comb.C_outer
#check A43.Comb.inner_neighbors
#check A43.Comb.separator_measured
#check A43.Comb.separator_card
#check A43.Comb.moving_bound
#check A43.Comb.normalized_bound
#check A43.Comb.depth_lower
#check A43.Comb.equal_interfaces
#check A43.Comb.success_empty_linear
#check A43.Comb.growing_depth
#check A43.Comb.sublinear_depth

#print axioms A43.Born.prob_sum
#print axioms A43.Born.pure_column
#print axioms A43.Born.average_eq
#print axioms A43.Born.column_unitary
#print axioms A43.Circuit.sum_branches
#print axioms A43.Circuit.Gate.mass_act
#print axioms A43.Circuit.mass_evolve
#print axioms A43.Circuit.born_normalization
#print axioms A43.Catalogue.normalized
#print axioms A43.Catalogue.same_size
#print axioms A43.Catalogue.zero_mass
#print axioms A43.Catalogue.zero_probability
#print axioms A43.Catalogue.failure_one
#print axioms A43.Catalogue.eqFive.limit
#print axioms A43.Catalogue.no_threshold
#print axioms A43.Catalogue.refutation
#print axioms A43.Catalogue.equation_five
#print axioms A43.entropy_le_log_of_rank
#print axioms A43.entropy_le_log_rank
#print axioms A43.Circuit.Split.move
#print axioms A43.Circuit.exists_closed_cut
#print axioms A43.Circuit.Split.transfer
#print axioms A43.Circuit.Split.closed_run
#print axioms A43.Circuit.Split.follow
#print axioms A43.Circuit.moving_split
#print axioms A43.Circuit.rank_separator
#print axioms A43.Circuit.entropy_separator
#print axioms A43.Circuit.entropy_terminal
#print axioms A43.Circuit.entropy_crossings
#print axioms A43.Circuit.layers_eq
#print axioms A43.Circuit.grid_separated
#print axioms A43.Circuit.entropy_grid_separator
#print axioms A43.Circuit.entropy_moving_cut
#print axioms A43.Comb.inner_subset
#print axioms A43.Comb.A_inner
#print axioms A43.Comb.C_outer
#print axioms A43.Comb.inner_neighbors
#print axioms A43.Comb.separator_measured
#print axioms A43.Comb.separator_card
#print axioms A43.Comb.moving_bound
#print axioms A43.Comb.normalized_bound
#print axioms A43.Comb.depth_lower
#print axioms A43.Comb.equal_interfaces
#print axioms A43.Comb.success_empty_linear
#print axioms A43.Comb.growing_depth
#print axioms A43.Comb.sublinear_depth

/- Scan all project declarations, including private and generated helpers,
even if a public theorem does not use them. -/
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
