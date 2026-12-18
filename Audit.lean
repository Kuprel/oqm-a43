import A43.Strips
import A43.Sweep
import A43.Rate
import A43.Interface
import A43.Touched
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
