import EffectiveMackeyGleason

open Lean Elab Command in
/-- Schedule a small batch of read-only commands as one snapshot.
Every check and dependency query uses the built-in command elaborator. -/
elab "audit_group_5 " c0:command c1:command c2:command c3:command c4:command c5:command c6:command c7:command c8:command c9:command : command => do
  let run ← wrapAsyncAsSnapshot (fun stx => do
    for child in stx.getArgs do
      elabCommand child) none
  let block := mkNullNode #[c0.raw, c1.raw, c2.raw, c3.raw, c4.raw, c5.raw, c6.raw, c7.raw, c8.raw, c9.raw]
  let task ← BaseIO.asTask (run block)
  logSnapshotTask { stx? := some block, task, cancelTk? := none }

open Lean Elab Command in
/-- Schedule a small batch of read-only commands as one snapshot.
Every check and dependency query uses the built-in command elaborator. -/
elab "audit_group_3 " c0:command c1:command c2:command c3:command c4:command c5:command : command => do
  let run ← wrapAsyncAsSnapshot (fun stx => do
    for child in stx.getArgs do
      elabCommand child) none
  let block := mkNullNode #[c0.raw, c1.raw, c2.raw, c3.raw, c4.raw, c5.raw]
  let task ← BaseIO.asTask (run block)
  logSnapshotTask { stx? := some block, task, cancelTk? := none }

audit_group_5
#check EMG.Accounts.support
#print axioms EMG.Accounts.support
#check EMG.Accounts.internal_bound
#print axioms EMG.Accounts.internal_bound
#check EMG.Accounts.split_charge
#print axioms EMG.Accounts.split_charge
#check EMG.Accounts.level_bound
#print axioms EMG.Accounts.level_bound
#check EMG.Accounts.merge_charge
#print axioms EMG.Accounts.merge_charge

audit_group_5
#check EMG.Jordan.Albert.ray_subset
#print axioms EMG.Jordan.Albert.ray_subset
#check EMG.Jordan.Albert.rightAdd
#print axioms EMG.Jordan.Albert.rightAdd
#check EMG.Jordan.Albert.pairChart
#print axioms EMG.Jordan.Albert.pairChart
#check EMG.Jordan.Albert.fixedChart
#print axioms EMG.Jordan.Albert.fixedChart
#check EMG.Jordan.Albert.exceptionalFit
#print axioms EMG.Jordan.Albert.exceptionalFit

audit_group_5
#check EMG.Jordan.Albert.threshold
#print axioms EMG.Jordan.Albert.threshold
#check EMG.Jordan.Albert.digit
#print axioms EMG.Jordan.Albert.digit
#check EMG.Jordan.Albert.diagonalBudget
#print axioms EMG.Jordan.Albert.diagonalBudget
#check EMG.Jordan.Albert.vectorDigit
#print axioms EMG.Jordan.Albert.vectorDigit
#check EMG.Jordan.Albert.signedBudget
#print axioms EMG.Jordan.Albert.signedBudget

audit_group_5
#check EMG.Jordan.Albert.Chart.axes_self
#print axioms EMG.Jordan.Albert.Chart.axes_self
#check EMG.Jordan.Albert.Chart.products
#print axioms EMG.Jordan.Albert.Chart.products
#check EMG.Jordan.Albert.Chart.axes_norm
#print axioms EMG.Jordan.Albert.Chart.axes_norm
#check EMG.Jordan.Albert.Chart.axes_continuous
#print axioms EMG.Jordan.Albert.Chart.axes_continuous
#check EMG.Jordan.Albert.Chart.axes_injective
#print axioms EMG.Jordan.Albert.Chart.axes_injective

audit_group_5
#check EMG.Jordan.Albert.slot_apply
#print axioms EMG.Jordan.Albert.slot_apply
#check EMG.Jordan.Albert.decompose
#print axioms EMG.Jordan.Albert.decompose
#check EMG.Jordan.Albert.corner_sub
#print axioms EMG.Jordan.Albert.corner_sub
#check EMG.Jordan.Albert.half
#print axioms EMG.Jordan.Albert.half
#check EMG.Jordan.Albert.positiveDiag
#print axioms EMG.Jordan.Albert.positiveDiag

audit_group_5
#check EMG.Jordan.Albert.ofMatrix
#print axioms EMG.Jordan.Albert.ofMatrix
#check EMG.Jordan.Albert.hermitian
#print axioms EMG.Jordan.Albert.hermitian
#check EMG.Jordan.Albert.zeroProducts
#print axioms EMG.Jordan.Albert.zeroProducts
#check EMG.Jordan.Albert.bits_subset
#print axioms EMG.Jordan.Albert.bits_subset
#check EMG.Jordan.Albert.corner_mem
#print axioms EMG.Jordan.Albert.corner_mem

audit_group_5
#check EMG.Jordan.Albert.Budget.zero
#print axioms EMG.Jordan.Albert.Budget.zero
#check EMG.Jordan.Albert.Budget.atom
#print axioms EMG.Jordan.Albert.Budget.atom
#check EMG.Jordan.Albert.Budget.add
#print axioms EMG.Jordan.Albert.Budget.add
#check EMG.Jordan.Albert.Layers.enlarge
#print axioms EMG.Jordan.Albert.Layers.enlarge
#check EMG.Jordan.Albert.layerValue
#print axioms EMG.Jordan.Albert.layerValue

audit_group_5
#check EMG.Jordan.Albert.peelClosure
#print axioms EMG.Jordan.Albert.peelClosure
#check EMG.Jordan.Albert.square
#print axioms EMG.Jordan.Albert.square
#check EMG.Jordan.Albert.projections_eq
#print axioms EMG.Jordan.Albert.projections_eq
#check EMG.Jordan.Albert.phaseCancel
#print axioms EMG.Jordan.Albert.phaseCancel
#check EMG.Jordan.Albert.Frame.norm_axis
#print axioms EMG.Jordan.Albert.Frame.norm_axis

audit_group_5
#check EMG.Jordan.Albert.Frame.axes
#print axioms EMG.Jordan.Albert.Frame.axes
#check EMG.Jordan.Albert.Frame.scalarEdge
#print axioms EMG.Jordan.Albert.Frame.scalarEdge
#check EMG.Jordan.Albert.Frame.axis_continuous
#print axioms EMG.Jordan.Albert.Frame.axis_continuous
#check EMG.Jordan.Albert.Frame.push_iff
#print axioms EMG.Jordan.Albert.Frame.push_iff
#check EMG.Jordan.Albert.cut_apply
#print axioms EMG.Jordan.Albert.cut_apply

audit_group_5
#check EMG.Jordan.Albert.cut_inner
#print axioms EMG.Jordan.Albert.cut_inner
#check EMG.Jordan.Albert.plane_apply
#print axioms EMG.Jordan.Albert.plane_apply
#check EMG.Jordan.Albert.leftAdd
#print axioms EMG.Jordan.Albert.leftAdd
#check EMG.Jordan.Albert.conjugateAdd
#print axioms EMG.Jordan.Albert.conjugateAdd
#check EMG.Jordan.Albert.twist_star
#print axioms EMG.Jordan.Albert.twist_star

audit_group_5
#check EMG.Jordan.Albert.action
#print axioms EMG.Jordan.Albert.action
#check EMG.Jordan.Albert.gram
#print axioms EMG.Jordan.Albert.gram
#check EMG.Jordan.Albert.Frame.norm_direction
#print axioms EMG.Jordan.Albert.Frame.norm_direction
#check EMG.Jordan.Albert.Frame.push_read
#print axioms EMG.Jordan.Albert.Frame.push_read
#check EMG.Jordan.Albert.Frame.read_push
#print axioms EMG.Jordan.Albert.Frame.read_push

audit_group_5
#check EMG.Jordan.Albert.Frame.model_image
#print axioms EMG.Jordan.Albert.Frame.model_image
#check EMG.Jordan.Albert.Frame.fit
#print axioms EMG.Jordan.Albert.Frame.fit
#check EMG.Jordan.Albert.Chart.orthogonal
#print axioms EMG.Jordan.Albert.Chart.orthogonal
#check EMG.Jordan.Albert.Chart.decode_apply
#print axioms EMG.Jordan.Albert.Chart.decode_apply
#check EMG.Jordan.Albert.Frame.bits
#print axioms EMG.Jordan.Albert.Frame.bits

audit_group_5
#check EMG.Jordan.Albert.Frame.ray
#print axioms EMG.Jordan.Albert.Frame.ray
#check EMG.Jordan.Albert.realChart
#print axioms EMG.Jordan.Albert.realChart
#check EMG.Jordan.Albert.ScalarFits.localFits
#print axioms EMG.Jordan.Albert.ScalarFits.localFits
#check EMG.Jordan.Albert.scalarFit
#print axioms EMG.Jordan.Albert.scalarFit
#check EMG.Jordan.Albert.matrixFit
#print axioms EMG.Jordan.Albert.matrixFit

audit_group_5
#check EMG.Jordan.Albert.Chart.second_unit
#print axioms EMG.Jordan.Albert.Chart.second_unit
#check EMG.Jordan.Albert.Chart.encode_norm
#print axioms EMG.Jordan.Albert.Chart.encode_norm
#check EMG.Jordan.Albert.Chart.decode_encode
#print axioms EMG.Jordan.Albert.Chart.decode_encode
#check EMG.Jordan.Albert.Chart.encode_mem
#print axioms EMG.Jordan.Albert.Chart.encode_mem
#check EMG.Jordan.Albert.Chart.encode_decode
#print axioms EMG.Jordan.Albert.Chart.encode_decode

audit_group_5
#check EMG.Jordan.Albert.Chart.half_encode
#print axioms EMG.Jordan.Albert.Chart.half_encode
#check EMG.Jordan.Albert.Chart.map_corner
#print axioms EMG.Jordan.Albert.Chart.map_corner
#check EMG.Jordan.Albert.Chart.read_corner
#print axioms EMG.Jordan.Albert.Chart.read_corner
#check EMG.Jordan.Albert.Chart.test_image
#print axioms EMG.Jordan.Albert.Chart.test_image
#check EMG.Jordan.Albert.Chart.fit
#print axioms EMG.Jordan.Albert.Chart.fit

audit_group_5
#check EMG.Jordan.Albert.zeroLayers
#print axioms EMG.Jordan.Albert.zeroLayers
#check EMG.Jordan.Albert.comparisonFunction
#print axioms EMG.Jordan.Albert.comparisonFunction
#check EMG.ball_cost
#print axioms EMG.ball_cost
#check EMG.rescale
#print axioms EMG.rescale
#check EMG.partition_cost
#print axioms EMG.partition_cost

audit_group_5
#check EMG.absorb_cost
#print axioms EMG.absorb_cost
#check EMG.finite_absorption
#print axioms EMG.finite_absorption
#check EMG.infinite_bound
#print axioms EMG.infinite_bound
#check EMG.bw_assembly
#print axioms EMG.bw_assembly
#check EMG.Averaging.unit_le
#print axioms EMG.Averaging.unit_le

audit_group_5
#check EMG.Averaging.contract
#print axioms EMG.Averaging.contract
#check EMG.Averaging.stable
#print axioms EMG.Averaging.stable
#check EMG.Averaging.trace_act
#print axioms EMG.Averaging.trace_act
#check EMG.Averaging.trace_hull
#print axioms EMG.Averaging.trace_hull
#check EMG.Averaging.simultaneous
#print axioms EMG.Averaging.simultaneous

audit_group_5
#check EMG.Balanced.move_pair
#print axioms EMG.Balanced.move_pair
#check EMG.Balanced.count_eq
#print axioms EMG.Balanced.count_eq
#check EMG.Balanced.mark_sum
#print axioms EMG.Balanced.mark_sum
#check EMG.Balanced.size_perm
#print axioms EMG.Balanced.size_perm
#check EMG.Balanced.balanced_exists
#print axioms EMG.Balanced.balanced_exists

audit_group_5
#check EMG.Balanced.half_bounds
#print axioms EMG.Balanced.half_bounds
#check EMG.Balanced.count_lower
#print axioms EMG.Balanced.count_lower
#check EMG.Balanced.choose_cut
#print axioms EMG.Balanced.choose_cut
#check EMG.ComplexCharts.balancedMix_unit
#print axioms EMG.ComplexCharts.balancedMix_unit
#check EMG.ComplexCharts.balancedMix_overlap
#print axioms EMG.ComplexCharts.balancedMix_overlap

audit_group_5
#check EMG.ComplexCharts.balanced_components
#print axioms EMG.ComplexCharts.balanced_components
#check EMG.ComplexCharts.balanced_axes_of_orthogonal
#print axioms EMG.ComplexCharts.balanced_axes_of_orthogonal
#check EMG.ComplexCharts.balanced_axes
#print axioms EMG.ComplexCharts.balanced_axes
#check EMG.BalancedCharge.natural
#print axioms EMG.BalancedCharge.natural
#check EMG.BalancedCharge.integer
#print axioms EMG.BalancedCharge.integer

audit_group_5
#check EMG.BalancedCharge.rational_bound
#print axioms EMG.BalancedCharge.rational_bound
#check EMG.BalancedCharge.real_bound
#print axioms EMG.BalancedCharge.real_bound
#check EMG.BalancedCharge.correction
#print axioms EMG.BalancedCharge.correction
#check EMG.Cascade.eliminate
#print axioms EMG.Cascade.eliminate
#check EMG.Cascade.seven_cost
#print axioms EMG.Cascade.seven_cost

audit_group_5
#check EMG.Cascade.seven_rounds
#print axioms EMG.Cascade.seven_rounds
#check EMG.Cascade.one_round
#print axioms EMG.Cascade.one_round
#check EMG.Cascade.four_rounds
#print axioms EMG.Cascade.four_rounds
#check EffectiveMackeyGleason.Barrier.of_tails
#print axioms EffectiveMackeyGleason.Barrier.of_tails
#check EffectiveMackeyGleason.Barrier.Law.integrable
#print axioms EffectiveMackeyGleason.Barrier.Law.integrable

audit_group_5
#check EffectiveMackeyGleason.Barrier.Law.comp
#print axioms EffectiveMackeyGleason.Barrier.Law.comp
#check EffectiveMackeyGleason.Barrier.Law.lower
#print axioms EffectiveMackeyGleason.Barrier.Law.lower
#check EffectiveMackeyGleason.Barrier.Law.grid_lower
#print axioms EffectiveMackeyGleason.Barrier.Law.grid_lower
#check EffectiveMackeyGleason.Barrier.chord
#print axioms EffectiveMackeyGleason.Barrier.chord
#check EffectiveMackeyGleason.Barrier.ratio_eq
#print axioms EffectiveMackeyGleason.Barrier.ratio_eq

audit_group_5
#check EffectiveMackeyGleason.Barrier.continuous_lower
#print axioms EffectiveMackeyGleason.Barrier.continuous_lower
#check EffectiveMackeyGleason.Barrier.sampled_lower
#print axioms EffectiveMackeyGleason.Barrier.sampled_lower
#check EffectiveMackeyGleason.Barrier.h_pos
#print axioms EffectiveMackeyGleason.Barrier.h_pos
#check EffectiveMackeyGleason.Barrier.explicit_ratio
#print axioms EffectiveMackeyGleason.Barrier.explicit_ratio
#check EffectiveMackeyGleason.Barrier.strict_ratio
#print axioms EffectiveMackeyGleason.Barrier.strict_ratio

audit_group_5
#check EffectiveMackeyGleason.Barrier.strict_lower
#print axioms EffectiveMackeyGleason.Barrier.strict_lower
#check EffectiveMackeyGleason.Barrier.quadratic_lower
#print axioms EffectiveMackeyGleason.Barrier.quadratic_lower
#check EffectiveMackeyGleason.Barrier.reciprocal_limit
#print axioms EffectiveMackeyGleason.Barrier.reciprocal_limit
#check EffectiveMackeyGleason.Barrier.ratio_limit
#print axioms EffectiveMackeyGleason.Barrier.ratio_limit
#check EffectiveMackeyGleason.Barrier.quadratic_limit
#print axioms EffectiveMackeyGleason.Barrier.quadratic_limit

audit_group_5
#check EffectiveMackeyGleason.Barrier.sample_obstruction
#print axioms EffectiveMackeyGleason.Barrier.sample_obstruction
#check EffectiveMackeyGleason.Barrier.exchange_hermitian
#print axioms EffectiveMackeyGleason.Barrier.exchange_hermitian
#check EffectiveMackeyGleason.Barrier.exchange_square
#print axioms EffectiveMackeyGleason.Barrier.exchange_square
#check EffectiveMackeyGleason.Barrier.exchange_axis
#print axioms EffectiveMackeyGleason.Barrier.exchange_axis
#check EffectiveMackeyGleason.Barrier.exchange_pinching
#print axioms EffectiveMackeyGleason.Barrier.exchange_pinching

audit_group_5
#check EffectiveMackeyGleason.Barrier.half_spectrum
#print axioms EffectiveMackeyGleason.Barrier.half_spectrum
#check EffectiveMackeyGleason.Barrier.half_tail
#print axioms EffectiveMackeyGleason.Barrier.half_tail
#check EffectiveMackeyGleason.Barrier.half_potential
#print axioms EffectiveMackeyGleason.Barrier.half_potential
#check EffectiveMackeyGleason.Barrier.exchange_attains
#print axioms EffectiveMackeyGleason.Barrier.exchange_attains
#check EffectiveMackeyGleason.Barrier.optimal_line
#print axioms EffectiveMackeyGleason.Barrier.optimal_line

audit_group_5
#check EffectiveMackeyGleason.Barrier.uniform_sample
#print axioms EffectiveMackeyGleason.Barrier.uniform_sample
#check EffectiveMackeyGleason.Barrier.weights
#print axioms EffectiveMackeyGleason.Barrier.weights
#check EffectiveMackeyGleason.Barrier.four_transfer
#print axioms EffectiveMackeyGleason.Barrier.four_transfer
#check EffectiveMackeyGleason.Barrier.repeated_obstruction
#print axioms EffectiveMackeyGleason.Barrier.repeated_obstruction
#check EffectiveMackeyGleason.Barrier.distinct_obstruction
#print axioms EffectiveMackeyGleason.Barrier.distinct_obstruction

audit_group_5
#check EffectiveMackeyGleason.Barrier.adaptive_obstruction
#print axioms EffectiveMackeyGleason.Barrier.adaptive_obstruction
#check EffectiveMackeyGleason.Barrier.dimension_obstruction
#print axioms EffectiveMackeyGleason.Barrier.dimension_obstruction
#check EffectiveMackeyGleason.Barrier.quadratic_obstruction
#print axioms EffectiveMackeyGleason.Barrier.quadratic_obstruction
#check EffectiveMackeyGleason.Barrier.axis_line
#print axioms EffectiveMackeyGleason.Barrier.axis_line
#check EffectiveMackeyGleason.Barrier.plane_products
#print axioms EffectiveMackeyGleason.Barrier.plane_products

audit_group_5
#check EffectiveMackeyGleason.Barrier.swap_hermitian
#print axioms EffectiveMackeyGleason.Barrier.swap_hermitian
#check EffectiveMackeyGleason.Barrier.swap_trace
#print axioms EffectiveMackeyGleason.Barrier.swap_trace
#check EffectiveMackeyGleason.Barrier.plus_line
#print axioms EffectiveMackeyGleason.Barrier.plus_line
#check EffectiveMackeyGleason.Barrier.minus_line
#print axioms EffectiveMackeyGleason.Barrier.minus_line
#check EffectiveMackeyGleason.Barrier.orthogonal_pairs
#print axioms EffectiveMackeyGleason.Barrier.orthogonal_pairs

audit_group_5
#check EffectiveMackeyGleason.Barrier.four_distinct
#print axioms EffectiveMackeyGleason.Barrier.four_distinct
#check EffectiveMackeyGleason.Barrier.balanced_four
#print axioms EffectiveMackeyGleason.Barrier.balanced_four
#check EffectiveMackeyGleason.Barrier.balanced_pair
#print axioms EffectiveMackeyGleason.Barrier.balanced_pair
#check EffectiveMackeyGleason.Barrier.pinching_psd
#print axioms EffectiveMackeyGleason.Barrier.pinching_psd
#check EffectiveMackeyGleason.Barrier.pinching_complement
#print axioms EffectiveMackeyGleason.Barrier.pinching_complement

audit_group_5
#check EffectiveMackeyGleason.Barrier.pinching_rank
#print axioms EffectiveMackeyGleason.Barrier.pinching_rank
#check EffectiveMackeyGleason.Barrier.pinching_trace
#print axioms EffectiveMackeyGleason.Barrier.pinching_trace
#check EffectiveMackeyGleason.Barrier.tail_mean
#print axioms EffectiveMackeyGleason.Barrier.tail_mean
#check EffectiveMackeyGleason.Barrier.tail_cap
#print axioms EffectiveMackeyGleason.Barrier.tail_cap
#check EffectiveMackeyGleason.Barrier.tail_range
#print axioms EffectiveMackeyGleason.Barrier.tail_range

audit_group_5
#check EffectiveMackeyGleason.Barrier.tail_antitone
#print axioms EffectiveMackeyGleason.Barrier.tail_antitone
#check EffectiveMackeyGleason.Barrier.reflected_law
#print axioms EffectiveMackeyGleason.Barrier.reflected_law
#check EffectiveMackeyGleason.Barrier.Line.mean
#print axioms EffectiveMackeyGleason.Barrier.Line.mean
#check EffectiveMackeyGleason.Barrier.Line.rank
#print axioms EffectiveMackeyGleason.Barrier.Line.rank
#check EffectiveMackeyGleason.Barrier.Line.law
#print axioms EffectiveMackeyGleason.Barrier.Line.law

audit_group_5
#check EffectiveMackeyGleason.Barrier.Line.obstruction
#print axioms EffectiveMackeyGleason.Barrier.Line.obstruction
#check EMG.BlockInputs.geometry
#print axioms EMG.BlockInputs.geometry
#check EMG.BlockInputs.linear_continuous
#print axioms EMG.BlockInputs.linear_continuous
#check EMG.BlockInputs.subtract
#print axioms EMG.BlockInputs.subtract
#check EMG.BlockInputs.borel_averages
#print axioms EMG.BlockInputs.borel_averages

audit_group_5
#check EMG.BlockInputs.measurable_fit
#print axioms EMG.BlockInputs.measurable_fit
#check EMG.BlockInputs.slices
#print axioms EMG.BlockInputs.slices
#check EMG.BlockInputs.scalar
#print axioms EMG.BlockInputs.scalar
#check EMG.BlockInputs.real_fit
#print axioms EMG.BlockInputs.real_fit
#check EMG.Boolean.split_cost
#print axioms EMG.Boolean.split_cost

audit_group_5
#check EMG.Boolean.match_ports
#print axioms EMG.Boolean.match_ports
#check EMG.Boolean.port_cost
#print axioms EMG.Boolean.port_cost
#check EMG.Boolean.vertex
#print axioms EMG.Boolean.vertex
#check EMG.Boolean.side
#print axioms EMG.Boolean.side
#check EMG.Boolean.routed
#print axioms EMG.Boolean.routed

audit_group_5
#check EMG.Boolean.fill
#print axioms EMG.Boolean.fill
#check EMG.Boolean.integer_budget
#print axioms EMG.Boolean.integer_budget
#check EMG.Boolean.balanced_lists
#print axioms EMG.Boolean.balanced_lists
#check EMG.Boolean.integer_lists
#print axioms EMG.Boolean.integer_lists
#check EMG.Boolean.repeated
#print axioms EMG.Boolean.repeated

audit_group_5
#check EMG.Boolean.signed
#print axioms EMG.Boolean.signed
#check EMG.BorelFit.Test.comp
#print axioms EMG.BorelFit.Test.comp
#check EMG.BorelFit.Test.integrable
#print axioms EMG.BorelFit.Test.integrable
#check EMG.BorelFit.estimate
#print axioms EMG.BorelFit.estimate
#check EMG.BorelFit.borel_orbit
#print axioms EMG.BorelFit.borel_orbit

audit_group_5
#check EMG.BorelFit.borel_positive_orbit
#print axioms EMG.BorelFit.borel_positive_orbit
#check EMG.BorelFit.test_aux
#print axioms EMG.BorelFit.test_aux
#check EMG.BorelFit.borel_frame_sum
#print axioms EMG.BorelFit.borel_frame_sum
#check EMG.BorelFit.borel_profile_eq
#print axioms EMG.BorelFit.borel_profile_eq
#check EMG.BorelFit.borel_complex_pole
#print axioms EMG.BorelFit.borel_complex_pole

audit_group_5
#check EMG.BorelFit.borel_complex_triple
#print axioms EMG.BorelFit.borel_complex_triple
#check EMG.BorelFit.borel_complex_mean_bound
#print axioms EMG.BorelFit.borel_complex_mean_bound
#check EMG.BorelFit.borel_complex_test_orbit
#print axioms EMG.BorelFit.borel_complex_test_orbit
#check EMG.BorelFit.borel_complex_moments
#print axioms EMG.BorelFit.borel_complex_moments
#check EMG.BorelFit.averages
#print axioms EMG.BorelFit.averages

audit_group_5
#check EMG.Invariant.continuous_action
#print axioms EMG.Invariant.continuous_action
#check EMG.Invariant.action_dense_injective
#print axioms EMG.Invariant.action_dense_injective
#check EMG.Invariant.reverse_borel
#print axioms EMG.Invariant.reverse_borel
#check EMG.Invariant.right_borel
#print axioms EMG.Invariant.right_borel
#check EMG.Capacity.incidence
#print axioms EMG.Capacity.incidence

audit_group_5
#check EMG.Capacity.poincare
#print axioms EMG.Capacity.poincare
#check EMG.Capacity.family
#print axioms EMG.Capacity.family
#check EMG.Capacity.linearization
#print axioms EMG.Capacity.linearization
#check EMG.Capacity.unrestricted
#print axioms EMG.Capacity.unrestricted
#check EMG.Capacity.local_borel
#print axioms EMG.Capacity.local_borel

audit_group_5
#check EMG.Cascade.product_pos
#print axioms EMG.Cascade.product_pos
#check EMG.Cascade.terminal
#print axioms EMG.Cascade.terminal
#check EMG.Cascade.iterate
#print axioms EMG.Cascade.iterate
#check EMG.Cascade.distance
#print axioms EMG.Cascade.distance
#check EMG.Center.localApprox_of_subspace
#print axioms EMG.Center.localApprox_of_subspace

audit_group_5
#check EMG.Center.project_sum
#print axioms EMG.Center.project_sum
#check EMG.Center.sum_unit
#print axioms EMG.Center.sum_unit
#check EMG.Center.block_error
#print axioms EMG.Center.block_error
#check EMG.Center.projected_defect
#print axioms EMG.Center.projected_defect
#check EMG.Center.glue
#print axioms EMG.Center.glue

audit_group_5
#check EMG.Center.cost_least
#print axioms EMG.Center.cost_least
#check EMG.Center.projected_bound
#print axioms EMG.Center.projected_bound
#check EMG.Center.restricted_least
#print axioms EMG.Center.restricted_least
#check EMG.Center.defect_neg
#print axioms EMG.Center.defect_neg
#check EMG.Center.signed_approx
#print axioms EMG.Center.signed_approx

audit_group_5
#check EMG.Center.signed_sum
#print axioms EMG.Center.signed_sum
#check EMG.Center.directSum
#print axioms EMG.Center.directSum
#check EMG.Center.pieces
#print axioms EMG.Center.pieces
#check EMG.Center.finiteTree
#print axioms EMG.Center.finiteTree
#check EMG.CenterCut.paste
#print axioms EMG.CenterCut.paste

audit_group_5
#check EMG.CenterCut.image
#print axioms EMG.CenterCut.image
#check EMG.CenterCut.glue_proj
#print axioms EMG.CenterCut.glue_proj
#check EMG.CenterCut.select_section
#print axioms EMG.CenterCut.select_section
#check EMG.CenterCut.weight_cont
#print axioms EMG.CenterCut.weight_cont
#check EMG.CenterCut.common_selection
#print axioms EMG.CenterCut.common_selection

audit_group_5
#check EMG.CenterCut.threshold
#print axioms EMG.CenterCut.threshold
#check EMG.CenterCut.eval_sides
#print axioms EMG.CenterCut.eval_sides
#check EMG.CenterCut.mass
#print axioms EMG.CenterCut.mass
#check EMG.CenterCut.central_compression
#print axioms EMG.CenterCut.central_compression
#check EMG.Compression.character_atoms_countable
#print axioms EMG.Compression.character_atoms_countable

audit_group_5
#check EMG.Compression.characterTail_eq_of_null
#print axioms EMG.Compression.characterTail_eq_of_null
#check EMG.Compression.characterTail_ae
#print axioms EMG.Compression.characterTail_ae
#check EMG.Compression.characterTail_antitone
#print axioms EMG.Compression.characterTail_antitone
#check EMG.Compression.characterTail_range
#print axioms EMG.Compression.characterTail_range
#check EMG.Compression.character_integral
#print axioms EMG.Compression.character_integral

audit_group_5
#check EMG.Compression.character_tailMesh
#print axioms EMG.Compression.character_tailMesh
#check EMG.Compression.character_mesh
#print axioms EMG.Compression.character_mesh
#check EMG.Compression.character_mesh_of_data
#print axioms EMG.Compression.character_mesh_of_data
#check EMG.Compression.character_compression
#print axioms EMG.Compression.character_compression
#check EMG.Compression.characterAverage_eq
#print axioms EMG.Compression.characterAverage_eq

audit_group_5
#check EMG.Compression.character_momentLaw
#print axioms EMG.Compression.character_momentLaw
#check EMG.Compression.characterMesh_split
#print axioms EMG.Compression.characterMesh_split
#check EMG.Charges.denominators
#print axioms EMG.Charges.denominators
#check EMG.Charges.rational
#print axioms EMG.Charges.rational
#check EMG.Charges.rational_maps
#print axioms EMG.Charges.rational_maps

audit_group_5
#check EMG.Charges.real_relation
#print axioms EMG.Charges.real_relation
#check EMG.Charges.join_almost
#print axioms EMG.Charges.join_almost
#check EMG.Charges.relation
#print axioms EMG.Charges.relation
#check EMG.Charges.size_on
#print axioms EMG.Charges.size_on
#check EMG.Charges.size_smul
#print axioms EMG.Charges.size_smul

audit_group_5
#check EMG.Charges.size_add
#print axioms EMG.Charges.size_add
#check EMG.Charges.correction
#print axioms EMG.Charges.correction
#check EMG.Charges.sharp_charge
#print axioms EMG.Charges.sharp_charge
#check EMG.Charges.boolean_charge
#print axioms EMG.Charges.boolean_charge
#check EMG.Charges.charge_of_graphs
#print axioms EMG.Charges.charge_of_graphs

audit_group_5
#check EMG.Charges.fit_of_graphs
#print axioms EMG.Charges.fit_of_graphs
#check EMG.Charges.projection_product
#print axioms EMG.Charges.projection_product
#check EMG.Charges.model_sums
#print axioms EMG.Charges.model_sums
#check EMG.Charges.model_charge
#print axioms EMG.Charges.model_charge
#check EMG.Charges.clopen_sums
#print axioms EMG.Charges.clopen_sums

audit_group_5
#check EMG.Charges.clopen_refinement
#print axioms EMG.Charges.clopen_refinement
#check EMG.Charges.clopen_charge
#print axioms EMG.Charges.clopen_charge
#check EMG.Charges.clopen_fit
#print axioms EMG.Charges.clopen_fit
#check EMG.block_data
#print axioms EMG.block_data
#check EMG.block_net
#print axioms EMG.block_net

audit_group_5
#check EMG.charts_fit
#print axioms EMG.charts_fit
#check EMG.Closure.liminf_ultrafilter
#print axioms EMG.Closure.liminf_ultrafilter
#check EMG.Closure.dual_limit
#print axioms EMG.Closure.dual_limit
#check EMG.Closure.closure_error
#print axioms EMG.Closure.closure_error
#check EMG.Closure.stage_norm
#print axioms EMG.Closure.stage_norm

audit_group_5
#check EMG.Closure.uhf_norm_closure
#print axioms EMG.Closure.uhf_norm_closure
#check EMG.Closure.one_third_not_dyadic
#print axioms EMG.Closure.one_third_not_dyadic
#check EMG.Closure.reflection_norm
#print axioms EMG.Closure.reflection_norm
#check EMG.Closure.close_trace_eq
#print axioms EMG.Closure.close_trace_eq
#check EMG.Closure.projection_distance_le
#print axioms EMG.Closure.projection_distance_le

audit_group_5
#check EMG.Closure.dyadic_of_closure
#print axioms EMG.Closure.dyadic_of_closure
#check EMG.Closure.non_dyadic_obstruction
#print axioms EMG.Closure.non_dyadic_obstruction
#check EMG.Closure.reflection_isometry
#print axioms EMG.Closure.reflection_isometry
#check EMG.Closure.eigenvalue_cut
#print axioms EMG.Closure.eigenvalue_cut
#check EMG.Closure.finite_projection_cut
#print axioms EMG.Closure.finite_projection_cut

audit_group_5
#check EMG.Closure.projection_density
#print axioms EMG.Closure.projection_density
#check EMG.Closure.singular_limit
#print axioms EMG.Closure.singular_limit
#check EMG.Closure.pure_singular
#print axioms EMG.Closure.pure_singular
#check EMG.Closure.exact_dual_error
#print axioms EMG.Closure.exact_dual_error
#check EMG.Closure.scaled_normal_error
#print axioms EMG.Closure.scaled_normal_error

audit_group_5
#check EMG.Closure.zero_defect
#print axioms EMG.Closure.zero_defect
#check EMG.Closure.vectorForm_apply
#print axioms EMG.Closure.vectorForm_apply
#check EMG.Closure.vector_state
#print axioms EMG.Closure.vector_state
#check EMG.Closure.compact_diagonal_zero
#print axioms EMG.Closure.compact_diagonal_zero
#check EMG.Closure.cofiniteTail_apply
#print axioms EMG.Closure.cofiniteTail_apply

audit_group_5
#check EMG.Closure.cofiniteTail_fix
#print axioms EMG.Closure.cofiniteTail_fix
#check EMG.Closure.operator_singular_state
#print axioms EMG.Closure.operator_singular_state
#check EMG.Closure.cylinder_trace_bound
#print axioms EMG.Closure.cylinder_trace_bound
#check EMG.Closure.small_trace_residual
#print axioms EMG.Closure.small_trace_residual
#check EMG.Closure.cylinder_singular_state
#print axioms EMG.Closure.cylinder_singular_state

audit_group_5
#check EMG.Closure.cofinite_projection
#print axioms EMG.Closure.cofinite_projection
#check EMG.Closure.complex_self
#print axioms EMG.Closure.complex_self
#check EMG.Closure.projection_form
#print axioms EMG.Closure.projection_form
#check EMG.Closure.operator_projection_norm
#print axioms EMG.Closure.operator_projection_norm
#check EMG.Closure.operator_complement_positive
#print axioms EMG.Closure.operator_complement_positive

audit_group_5
#check EMG.Closure.operator_order_unit
#print axioms EMG.Closure.operator_order_unit
#check EMG.Closure.cofiniteTail_kill
#print axioms EMG.Closure.cofiniteTail_kill
#check EMG.Closure.column_tail_null
#print axioms EMG.Closure.column_tail_null
#check EMG.Closure.operator_obstruction
#print axioms EMG.Closure.operator_obstruction
#check EMG.Codebook.extend_pairs
#print axioms EMG.Codebook.extend_pairs

audit_group_5
#check EMG.Codebook.reserve_spec
#print axioms EMG.Codebook.reserve_spec
#check EMG.Codebook.small_words
#print axioms EMG.Codebook.small_words
#check EMG.Codebook.balanced_words
#print axioms EMG.Codebook.balanced_words
#check EMG.Codebook.seven_cuts
#print axioms EMG.Codebook.seven_cuts
#check EMG.Codebook.singleton_rows
#print axioms EMG.Codebook.singleton_rows

audit_group_5
#check EMG.Codebook.unorient
#print axioms EMG.Codebook.unorient
#check EMG.Codebook.correlation_bound
#print axioms EMG.Codebook.correlation_bound
#check EMG.Codebook.reflection_distance
#print axioms EMG.Codebook.reflection_distance
#check EMG.Codebook.avg_mul
#print axioms EMG.Codebook.avg_mul
#check EMG.Codebook.matched_gain
#print axioms EMG.Codebook.matched_gain

audit_group_5
#check EMG.Codebook.fixed_le
#print axioms EMG.Codebook.fixed_le
#check EMG.Codebook.ranks
#print axioms EMG.Codebook.ranks
#check EMG.Codebook.signed_rank
#print axioms EMG.Codebook.signed_rank
#check EMG.Codebook.block_ranks
#print axioms EMG.Codebook.block_ranks
#check EMG.Codebook.survival
#print axioms EMG.Codebook.survival

audit_group_5
#check EMG.Codebook.matching_energy
#print axioms EMG.Codebook.matching_energy
#check EMG.Codebook.angle_gain
#print axioms EMG.Codebook.angle_gain
#check EMG.Codebook.projector_properties
#print axioms EMG.Codebook.projector_properties
#check EMG.Codebook.simultaneous
#print axioms EMG.Codebook.simultaneous
#check EMG.Codebook.diagonal_of_separated
#print axioms EMG.Codebook.diagonal_of_separated

audit_group_5
#check EMG.Codebook.choose_row
#print axioms EMG.Codebook.choose_row
#check EMG.Codebook.three_rows
#print axioms EMG.Codebook.three_rows
#check EMG.Codebook.schedule
#print axioms EMG.Codebook.schedule
#check EMG.Codebook.energy_nonneg
#print axioms EMG.Codebook.energy_nonneg
#check EMG.Codebook.diag_nonneg
#print axioms EMG.Codebook.diag_nonneg

audit_group_5
#check EMG.Codebook.scalar_bound
#print axioms EMG.Codebook.scalar_bound
#check EMG.Codebook.off_centered
#print axioms EMG.Codebook.off_centered
#check EMG.Codebook.mean_energy
#print axioms EMG.Codebook.mean_energy
#check EMG.Codebook.prefix_count
#print axioms EMG.Codebook.prefix_count
#check EMG.Codebook.prefix_error
#print axioms EMG.Codebook.prefix_error

audit_group_5
#check EMG.Codebook.circular_error
#print axioms EMG.Codebook.circular_error
#check EMG.Codebook.signs
#print axioms EMG.Codebook.signs
#check EMG.Codebook.entry_self
#print axioms EMG.Codebook.entry_self
#check EMG.Codebook.entry_pair
#print axioms EMG.Codebook.entry_pair
#check EMG.Codebook.entry_bound
#print axioms EMG.Codebook.entry_bound

audit_group_5
#check EMG.Codebook.total_cost
#print axioms EMG.Codebook.total_cost
#check EMG.Codebook.reflection_trace
#print axioms EMG.Codebook.reflection_trace
#check EMG.Codebook.distance_identity
#print axioms EMG.Codebook.distance_identity
#check EMG.Codebook.trial_distance
#print axioms EMG.Codebook.trial_distance
#check EMG.Codebook.trial_moment
#print axioms EMG.Codebook.trial_moment

audit_group_5
#check EMG.Codebook.average_distance
#print axioms EMG.Codebook.average_distance
#check EMG.Codebook.average_moment
#print axioms EMG.Codebook.average_moment
#check EMG.Codebook.twice
#print axioms EMG.Codebook.twice
#check EMG.Codebook.partner_eq
#print axioms EMG.Codebook.partner_eq
#check EMG.Codebook.fixed_count
#print axioms EMG.Codebook.fixed_count

audit_group_5
#check EMG.Codebook.label_partner
#print axioms EMG.Codebook.label_partner
#check EMG.Codebook.label_cases
#print axioms EMG.Codebook.label_cases
#check EMG.Codebook.reflection_sq
#print axioms EMG.Codebook.reflection_sq
#check EMG.Codebook.reflection_star
#print axioms EMG.Codebook.reflection_star
#check EMG.Codebook.trace_reflection
#print axioms EMG.Codebook.trace_reflection

audit_group_5
#check EMG.Codebook.oriented_trace
#print axioms EMG.Codebook.oriented_trace
#check EMG.Codebook.oriented_sq
#print axioms EMG.Codebook.oriented_sq
#check EMG.Codebook.oriented_star
#print axioms EMG.Codebook.oriented_star
#check EMG.Codebook.negative_star
#print axioms EMG.Codebook.negative_star
#check EMG.Codebook.negative_sq
#print axioms EMG.Codebook.negative_sq

audit_group_5
#check EMG.Codebook.negative_rank
#print axioms EMG.Codebook.negative_rank
#check EMG.Codebook.pinched_star
#print axioms EMG.Codebook.pinched_star
#check EMG.Codebook.pinched_cut
#print axioms EMG.Codebook.pinched_cut
#check EMG.Codebook.spectral_law
#print axioms EMG.Codebook.spectral_law
#check EMG.Codebook.spectral_gain
#print axioms EMG.Codebook.spectral_gain

audit_group_5
#check EMG.Codebook.profile_bounds
#print axioms EMG.Codebook.profile_bounds
#check EMG.Codebook.profile_mean
#print axioms EMG.Codebook.profile_mean
#check EMG.Codebook.select_avg
#print axioms EMG.Codebook.select_avg
#check EMG.Codebook.common_cut
#print axioms EMG.Codebook.common_cut
#check EMG.Codebook.complete_blocks
#print axioms EMG.Codebook.complete_blocks

audit_group_5
#check EMG.Codebook.remainder_fraction
#print axioms EMG.Codebook.remainder_fraction
#check EMG.Codebook.residual_cost
#print axioms EMG.Codebook.residual_cost
#check EMG.Codebook.residual_gain
#print axioms EMG.Codebook.residual_gain
#check EMG.Codebook.avg_const
#print axioms EMG.Codebook.avg_const
#check EMG.Codebook.avg_sum
#print axioms EMG.Codebook.avg_sum

audit_group_5
#check EMG.Codebook.avg_le
#print axioms EMG.Codebook.avg_le
#check EMG.Codebook.avg_sub
#print axioms EMG.Codebook.avg_sub
#check EMG.Codebook.invariant
#print axioms EMG.Codebook.invariant
#check EMG.Codebook.uniform_one
#print axioms EMG.Codebook.uniform_one
#check EMG.Codebook.uniform_two
#print axioms EMG.Codebook.uniform_two

audit_group_5
#check EMG.Codes.read_inj
#print axioms EMG.Codes.read_inj
#check EMG.Codes.unique
#print axioms EMG.Codes.unique
#check EMG.Codes.fits
#print axioms EMG.Codes.fits
#check EMG.Codes.separates
#print axioms EMG.Codes.separates
#check EMG.Codes.column_cap
#print axioms EMG.Codes.column_cap

audit_group_5
#check EMG.Codes.small_counts
#print axioms EMG.Codes.small_counts
#check EMG.Codes.capacity
#print axioms EMG.Codes.capacity
#check EMG.Codes.four_rows
#print axioms EMG.Codes.four_rows
#check EMG.Codes.diagonal
#print axioms EMG.Codes.diagonal
#check EMG.ComplexCharts.unit_inner
#print axioms EMG.ComplexCharts.unit_inner

audit_group_5
#check EMG.ComplexCharts.norm_unit
#print axioms EMG.ComplexCharts.norm_unit
#check EMG.ComplexCharts.normalize
#print axioms EMG.ComplexCharts.normalize
#check EMG.ComplexCharts.third
#print axioms EMG.ComplexCharts.third
#check EMG.ComplexCharts.adjust
#print axioms EMG.ComplexCharts.adjust
#check EMG.ComplexCharts.second
#print axioms EMG.ComplexCharts.second

audit_group_5
#check EMG.ComplexCharts.embed_inner
#print axioms EMG.ComplexCharts.embed_inner
#check EMG.ComplexCharts.embed_unit
#print axioms EMG.ComplexCharts.embed_unit
#check EMG.ComplexCharts.embed_neg
#print axioms EMG.ComplexCharts.embed_neg
#check EMG.ComplexCharts.pair_axes
#print axioms EMG.ComplexCharts.pair_axes
#check EMG.ComplexCharts.projected
#print axioms EMG.ComplexCharts.projected

audit_group_5
#check EMG.ComplexCharts.phase
#print axioms EMG.ComplexCharts.phase
#check EMG.ComplexCharts.residual_sq
#print axioms EMG.ComplexCharts.residual_sq
#check EMG.ComplexCharts.chord
#print axioms EMG.ComplexCharts.chord
#check EMG.ComplexCharts.vector_unit
#print axioms EMG.ComplexCharts.vector_unit
#check EMG.ComplexCharts.vector_project
#print axioms EMG.ComplexCharts.vector_project

audit_group_5
#check EMG.ComplexCharts.chart_project
#print axioms EMG.ComplexCharts.chart_project
#check EMG.ComplexCharts.chart_orth
#print axioms EMG.ComplexCharts.chart_orth
#check EMG.ComplexCharts.chart_frame
#print axioms EMG.ComplexCharts.chart_frame
#check EMG.ComplexCharts.charts_of_domination
#print axioms EMG.ComplexCharts.charts_of_domination
#check EMG.ComplexCharts.charts
#print axioms EMG.ComplexCharts.charts

audit_group_5
#check EMG.ComplexCharts.outer_self
#print axioms EMG.ComplexCharts.outer_self
#check EMG.ComplexCharts.outer_action
#print axioms EMG.ComplexCharts.outer_action
#check EMG.ComplexCharts.axes_orthonormal
#print axioms EMG.ComplexCharts.axes_orthonormal
#check EMG.ComplexCharts.resolution
#print axioms EMG.ComplexCharts.resolution
#check EMG.ComplexCharts.ket_val
#print axioms EMG.ComplexCharts.ket_val

audit_group_5
#check EMG.ComplexCharts.ket_unit
#print axioms EMG.ComplexCharts.ket_unit
#check EMG.ComplexCharts.matrix_charts
#print axioms EMG.ComplexCharts.matrix_charts
#check EMG.ComplexCharts.action_mul
#print axioms EMG.ComplexCharts.action_mul
#check EMG.ComplexCharts.outer_trace
#print axioms EMG.ComplexCharts.outer_trace
#check EMG.ComplexCharts.outer_fixed
#print axioms EMG.ComplexCharts.outer_fixed

audit_group_5
#check EMG.ComplexCharts.outer_square
#print axioms EMG.ComplexCharts.outer_square
#check EMG.ComplexCharts.trace_norm
#print axioms EMG.ComplexCharts.trace_norm
#check EMG.ComplexCharts.trace_faithful
#print axioms EMG.ComplexCharts.trace_faithful
#check EMG.ComplexCharts.fixed_unit
#print axioms EMG.ComplexCharts.fixed_unit
#check EMG.ComplexCharts.matrix_ray
#print axioms EMG.ComplexCharts.matrix_ray

audit_group_5
#check EMG.ComplexCharts.operator_vector
#print axioms EMG.ComplexCharts.operator_vector
#check EMG.ComplexCharts.standard_charts
#print axioms EMG.ComplexCharts.standard_charts
#check EMG.Compression.rho_pos
#print axioms EMG.Compression.rho_pos
#check EMG.Compression.h_nonneg
#print axioms EMG.Compression.h_nonneg
#check EMG.Compression.h_sq
#print axioms EMG.Compression.h_sq

audit_group_5
#check EMG.Compression.h_half
#print axioms EMG.Compression.h_half
#check EMG.Compression.centered_trace
#print axioms EMG.Compression.centered_trace
#check EMG.Compression.tangent
#print axioms EMG.Compression.tangent
#check EMG.Compression.variance
#print axioms EMG.Compression.variance
#check EMG.Compression.integrated_tangent
#print axioms EMG.Compression.integrated_tangent

audit_group_5
#check EMG.Compression.energy_loss
#print axioms EMG.Compression.energy_loss
#check EMG.Compression.root_entropy
#print axioms EMG.Compression.root_entropy
#check EMG.Compression.regularization
#print axioms EMG.Compression.regularization
#check EMG.Compression.common_cut
#print axioms EMG.Compression.common_cut
#check EMG.Compression.compression
#print axioms EMG.Compression.compression

audit_group_5
#check EMG.Compression.gamma_bounds
#print axioms EMG.Compression.gamma_bounds
#check EMG.Compression.recurrence
#print axioms EMG.Compression.recurrence
#check EMG.Compression.reciprocal_block
#print axioms EMG.Compression.reciprocal_block
#check EMG.Compression.geometric_decay
#print axioms EMG.Compression.geometric_decay
#check EMG.Compression.tree_loss
#print axioms EMG.Compression.tree_loss

audit_group_5
#check EMG.Compression.rem_step
#print axioms EMG.Compression.rem_step
#check EMG.Compression.rem_bounds
#print axioms EMG.Compression.rem_bounds
#check EMG.Compression.internal_budget
#print axioms EMG.Compression.internal_budget
#check EMG.Compression.leaf_budget
#print axioms EMG.Compression.leaf_budget
#check EMG.Compression.layer_contraction
#print axioms EMG.Compression.layer_contraction

audit_group_5
#check EMG.Compression.layer_support
#print axioms EMG.Compression.layer_support
#check EMG.Compression.root_charge
#print axioms EMG.Compression.root_charge
#check EMG.Compression.early_leaf
#print axioms EMG.Compression.early_leaf
#check EMG.Compression.internal_charge
#print axioms EMG.Compression.internal_charge
#check EMG.Compression.high_low
#print axioms EMG.Compression.high_low

audit_group_5
#check EMG.Compression.node_charge
#print axioms EMG.Compression.node_charge
#check EMG.Compression.merge_level
#print axioms EMG.Compression.merge_level
#check EMG.Compression.all_leaves
#print axioms EMG.Compression.all_leaves
#check EMG.Compression.internal_layer
#print axioms EMG.Compression.internal_layer
#check EMG.Compression.leaf_charge
#print axioms EMG.Compression.leaf_charge

audit_group_5
#check EMG.Compression.terminal_total
#print axioms EMG.Compression.terminal_total
#check EMG.Compression.telescope
#print axioms EMG.Compression.telescope
#check EMG.Compression.noise_budget
#print axioms EMG.Compression.noise_budget
#check EMG.Compression.per_piece
#print axioms EMG.Compression.per_piece
#check EMG.Compression.h_rising
#print axioms EMG.Compression.h_rising

audit_group_5
#check EMG.Compression.h_falling
#print axioms EMG.Compression.h_falling
#check EMG.Compression.cell_bound
#print axioms EMG.Compression.cell_bound
#check EMG.Compression.grid_error
#print axioms EMG.Compression.grid_error
#check EMG.Compression.child_mesh
#print axioms EMG.Compression.child_mesh
#check EMG.Compression.finite_moments
#print axioms EMG.Compression.finite_moments

audit_group_5
#check EMG.Compression.weighted_tree
#print axioms EMG.Compression.weighted_tree
#check EMG.Constants.G₀_pos
#print axioms EMG.Constants.G₀_pos
#check EMG.Constants.G₁_pos
#print axioms EMG.Constants.G₁_pos
#check EMG.Constants.G₁_eq
#print axioms EMG.Constants.G₁_eq
#check EMG.Constants.Cnorm_eq
#print axioms EMG.Constants.Cnorm_eq

audit_group_5
#check EMG.Constants.a₀_eq
#print axioms EMG.Constants.a₀_eq
#check EMG.Constants.c_eq
#print axioms EMG.Constants.c_eq
#check EMG.Constants.e₀_pos
#print axioms EMG.Constants.e₀_pos
#check EMG.Constants.boot_pos
#print axioms EMG.Constants.boot_pos
#check EMG.Constants.D_pos
#print axioms EMG.Constants.D_pos

audit_group_5
#check EMG.Constants.c_pos
#print axioms EMG.Constants.c_pos
#check EMG.Constants.sqrt31_bounds
#print axioms EMG.Constants.sqrt31_bounds
#check EMG.Constants.kappa_den_pos
#print axioms EMG.Constants.kappa_den_pos
#check EMG.Constants.kappa_pos
#print axioms EMG.Constants.kappa_pos
#check EMG.Constants.kappa_bounds
#print axioms EMG.Constants.kappa_bounds

audit_group_5
#check EMG.Constants.sqrt2_bounds
#print axioms EMG.Constants.sqrt2_bounds
#check EMG.Constants.δ₀_bounds
#print axioms EMG.Constants.δ₀_bounds
#check EMG.Constants.k₀_lt_e₀
#print axioms EMG.Constants.k₀_lt_e₀
#check EMG.Constants.net_den_gt_one
#print axioms EMG.Constants.net_den_gt_one
#check EMG.Constants.fixed_fee_lt_boot
#print axioms EMG.Constants.fixed_fee_lt_boot

audit_group_5
#check EMG.Constants.boot_arms
#print axioms EMG.Constants.boot_arms
#check EMG.Constants.boot_max
#print axioms EMG.Constants.boot_max
#check EMG.Constants.fixedNet_range
#print axioms EMG.Constants.fixedNet_range
#check EMG.Constants.fixedNet_absorb
#print axioms EMG.Constants.fixedNet_absorb
#check EMG.Constants.KA_pow
#print axioms EMG.Constants.KA_pow

audit_group_5
#check EMG.Constants.boot_max_K
#print axioms EMG.Constants.boot_max_K
#check EMG.Constants.boot_upper
#print axioms EMG.Constants.boot_upper
#check EMG.Constants.boot_G₀_tight
#print axioms EMG.Constants.boot_G₀_tight
#check EMG.Constants.boot_G₁_tight
#print axioms EMG.Constants.boot_G₁_tight
#check EMG.Constants.boot_G₀_lt
#print axioms EMG.Constants.boot_G₀_lt

audit_group_5
#check EMG.Constants.boot_G₁_lt
#print axioms EMG.Constants.boot_G₁_lt
#check EMG.Constants.prefix_upper
#print axioms EMG.Constants.prefix_upper
#check EMG.Constants.prefix_G₀_lt
#print axioms EMG.Constants.prefix_G₀_lt
#check EMG.Constants.prefix_G₁_lt
#print axioms EMG.Constants.prefix_G₁_lt
#check EMG.Constants.infinite_G₀_lt
#print axioms EMG.Constants.infinite_G₀_lt

audit_group_5
#check EMG.Constants.infinite_G₁_lt
#print axioms EMG.Constants.infinite_G₁_lt
#check EMG.Constants.prefix_G₀_bits
#print axioms EMG.Constants.prefix_G₀_bits
#check EMG.Constants.prefix_G₁_bits
#print axioms EMG.Constants.prefix_G₁_bits
#check EMG.Constants.boolean_cut
#print axioms EMG.Constants.boolean_cut
#check EMG.Constants.boolean_fees
#print axioms EMG.Constants.boolean_fees

audit_group_5
#check EMG.Constants.coordinate_sum
#print axioms EMG.Constants.coordinate_sum
#check EMG.Constants.coordinate_norm
#print axioms EMG.Constants.coordinate_norm
#check EMG.Constants.rank_one_sum
#print axioms EMG.Constants.rank_one_sum
#check EMG.Constants.product_fee
#print axioms EMG.Constants.product_fee
#check EMG.Constants.product_block
#print axioms EMG.Constants.product_block

audit_group_5
#check EMG.Constants.two_ray_fee
#print axioms EMG.Constants.two_ray_fee
#check EMG.Constants.grid_width
#print axioms EMG.Constants.grid_width
#check EMG.Constants.grid_card
#print axioms EMG.Constants.grid_card
#check EMG.Constants.grid_strict
#print axioms EMG.Constants.grid_strict
#check EMG.Constants.net_fee
#print axioms EMG.Constants.net_fee

audit_group_5
#check EMG.Constants.fixedNet_boot
#print axioms EMG.Constants.fixedNet_boot
#check EMG.Constants.rank_fee
#print axioms EMG.Constants.rank_fee
#check EMG.Constants.fixed_grid_boot
#print axioms EMG.Constants.fixed_grid_boot
#check EMG.Constants.radial_add
#print axioms EMG.Constants.radial_add
#check EMG.Constants.radial_step
#print axioms EMG.Constants.radial_step

audit_group_5
#check EMG.Constants.radial_affine
#print axioms EMG.Constants.radial_affine
#check EMG.Constants.real_moments
#print axioms EMG.Constants.real_moments
#check EMG.Constants.complex_moments
#print axioms EMG.Constants.complex_moments
#check EMG.Constants.real_borel_cap
#print axioms EMG.Constants.real_borel_cap
#check EMG.Constants.complex_borel_cap
#print axioms EMG.Constants.complex_borel_cap

audit_group_5
#check EMG.Constants.pi_upper
#print axioms EMG.Constants.pi_upper
#check EMG.Constants.latitude_step
#print axioms EMG.Constants.latitude_step
#check EMG.Constants.latitude_bounds
#print axioms EMG.Constants.latitude_bounds
#check EMG.Constants.latitude_iterate
#print axioms EMG.Constants.latitude_iterate
#check EMG.Constants.low_latitude
#print axioms EMG.Constants.low_latitude

audit_group_5
#check EMG.Constants.high_latitude
#print axioms EMG.Constants.high_latitude
#check EMG.Constants.pole_transfer
#print axioms EMG.Constants.pole_transfer
#check EMG.Constants.pole_borel
#print axioms EMG.Constants.pole_borel
#check EMG.Constants.poleScale_sq
#print axioms EMG.Constants.poleScale_sq
#check EMG.Constants.pole_large
#print axioms EMG.Constants.pole_large

audit_group_5
#check EMG.Constants.pole_optimized
#print axioms EMG.Constants.pole_optimized
#check EMG.Constants.real_bootstrap
#print axioms EMG.Constants.real_bootstrap
#check EMG.Constants.complex_slice
#print axioms EMG.Constants.complex_slice
#check EMG.Constants.envelope_spec
#print axioms EMG.Constants.envelope_spec
#check EMG.Constants.local_to_global
#print axioms EMG.Constants.local_to_global

audit_group_5
#check EMG.Constants.envelope_frame
#print axioms EMG.Constants.envelope_frame
#check EMG.TracialCut.variance
#print axioms EMG.TracialCut.variance
#check EMG.TracialCut.score_combo
#print axioms EMG.TracialCut.score_combo
#check EMG.TracialCut.cost_convex
#print axioms EMG.TracialCut.cost_convex
#check EMG.TracialCut.continuous_cost
#print axioms EMG.TracialCut.continuous_cost

audit_group_5
#check EMG.TracialCut.score_scale
#print axioms EMG.TracialCut.score_scale
#check EMG.TracialCut.score_add
#print axioms EMG.TracialCut.score_add
#check EMG.TracialCut.cost_parts
#print axioms EMG.TracialCut.cost_parts
#check EMG.TracialCut.mirror_score
#print axioms EMG.TracialCut.mirror_score
#check EMG.TracialCut.spectral_bound
#print axioms EMG.TracialCut.spectral_bound

audit_group_5
#check EMG.TracialCut.split_unit
#print axioms EMG.TracialCut.split_unit
#check EMG.TracialCut.unit_bound
#print axioms EMG.TracialCut.unit_bound
#check EMG.ConvexRows.cancellation
#print axioms EMG.ConvexRows.cancellation
#check EMG.ConvexRows.diameter
#print axioms EMG.ConvexRows.diameter
#check EMG.ConvexRows.exchange
#print axioms EMG.ConvexRows.exchange

audit_group_5
#check EMG.ConvexRows.rescale
#print axioms EMG.ConvexRows.rescale
#check EMG.ConvexRows.descend
#print axioms EMG.ConvexRows.descend
#check EMG.ConvexRows.halve
#print axioms EMG.ConvexRows.halve
#check EMG.ConvexRows.generator
#print axioms EMG.ConvexRows.generator
#check EMG.ConvexRows.test_list
#print axioms EMG.ConvexRows.test_list

audit_group_5
#check EMG.ConvexRows.ticket_nonneg
#print axioms EMG.ConvexRows.ticket_nonneg
#check EMG.ConvexRows.ball_fit
#print axioms EMG.ConvexRows.ball_fit
#check EMG.ConvexRows.transport_family
#print axioms EMG.ConvexRows.transport_family
#check EMG.ConvexRows.prescribed_parent
#print axioms EMG.ConvexRows.prescribed_parent
#check EMG.ConvexRows.prescribed_child
#print axioms EMG.ConvexRows.prescribed_child

audit_group_5
#check EMG.ConvexRows.average_const
#print axioms EMG.ConvexRows.average_const
#check EMG.ConvexRows.avg_bounds
#print axioms EMG.ConvexRows.avg_bounds
#check EMG.ConvexRows.invisible_rest
#print axioms EMG.ConvexRows.invisible_rest
#check EMG.ConvexRows.column_one
#print axioms EMG.ConvexRows.column_one
#check EMG.ConvexRows.cancel_of_entry
#print axioms EMG.ConvexRows.cancel_of_entry

audit_group_5
#check EMG.ConvexRows.graph_tests
#print axioms EMG.ConvexRows.graph_tests
#check EMG.ConvexRows.fit_center
#print axioms EMG.ConvexRows.fit_center
#check EMG.ConvexRows.recover
#print axioms EMG.ConvexRows.recover
#check EMG.ConvexRows.rectangle
#print axioms EMG.ConvexRows.rectangle
#check EMG.ConvexRows.center_neg
#print axioms EMG.ConvexRows.center_neg

audit_group_5
#check EMG.ConvexRows.center_zero
#print axioms EMG.ConvexRows.center_zero
#check EMG.ConvexRows.upper_le
#print axioms EMG.ConvexRows.upper_le
#check EMG.ConvexRows.le_upper
#print axioms EMG.ConvexRows.le_upper
#check EMG.ConvexRows.center_error
#print axioms EMG.ConvexRows.center_error
#check EMG.ConvexRows.center_bound
#print axioms EMG.ConvexRows.center_bound

audit_group_5
#check EMG.ConvexRows.half_center
#print axioms EMG.ConvexRows.half_center
#check EMG.ConvexRows.triple
#print axioms EMG.ConvexRows.triple
#check EMG.ConvexRows.double_tree
#print axioms EMG.ConvexRows.double_tree
#check EMG.ConvexRows.vertex
#print axioms EMG.ConvexRows.vertex
#check EffectiveMackeyGleason.CoordinateSchedule.rounds_low
#print axioms EffectiveMackeyGleason.CoordinateSchedule.rounds_low

audit_group_5
#check EffectiveMackeyGleason.CoordinateSchedule.rounds_main
#print axioms EffectiveMackeyGleason.CoordinateSchedule.rounds_main
#check EffectiveMackeyGleason.CoordinateSchedule.low_bits
#print axioms EffectiveMackeyGleason.CoordinateSchedule.low_bits
#check EffectiveMackeyGleason.CoordinateSchedule.high_bits
#print axioms EffectiveMackeyGleason.CoordinateSchedule.high_bits
#check EffectiveMackeyGleason.CoordinateSchedule.smaller_card
#print axioms EffectiveMackeyGleason.CoordinateSchedule.smaller_card
#check EffectiveMackeyGleason.CoordinateSchedule.smaller_half
#print axioms EffectiveMackeyGleason.CoordinateSchedule.smaller_half

audit_group_5
#check EffectiveMackeyGleason.CoordinateSchedule.smaller_empty
#print axioms EffectiveMackeyGleason.CoordinateSchedule.smaller_empty
#check EffectiveMackeyGleason.CoordinateSchedule.singleton_raw
#print axioms EffectiveMackeyGleason.CoordinateSchedule.singleton_raw
#check EffectiveMackeyGleason.CoordinateSchedule.singleton_cut
#print axioms EffectiveMackeyGleason.CoordinateSchedule.singleton_cut
#check EffectiveMackeyGleason.CoordinateSchedule.singleton_padding
#print axioms EffectiveMackeyGleason.CoordinateSchedule.singleton_padding
#check EffectiveMackeyGleason.CoordinateSchedule.high_padding
#print axioms EffectiveMackeyGleason.CoordinateSchedule.high_padding

audit_group_5
#check EffectiveMackeyGleason.CoordinateSchedule.singleton_cut_padding
#print axioms EffectiveMackeyGleason.CoordinateSchedule.singleton_cut_padding
#check EffectiveMackeyGleason.CoordinateSchedule.high_cut_padding
#print axioms EffectiveMackeyGleason.CoordinateSchedule.high_cut_padding
#check EffectiveMackeyGleason.CoordinateSchedule.singleton_cap
#print axioms EffectiveMackeyGleason.CoordinateSchedule.singleton_cap
#check EffectiveMackeyGleason.CoordinateSchedule.low_cap
#print axioms EffectiveMackeyGleason.CoordinateSchedule.low_cap
#check EffectiveMackeyGleason.CoordinateSchedule.high_cap
#print axioms EffectiveMackeyGleason.CoordinateSchedule.high_cap

audit_group_5
#check EffectiveMackeyGleason.CoordinateSchedule.three_row_cap
#print axioms EffectiveMackeyGleason.CoordinateSchedule.three_row_cap
#check EffectiveMackeyGleason.CoordinateSchedule.bits_injective
#print axioms EffectiveMackeyGleason.CoordinateSchedule.bits_injective
#check EffectiveMackeyGleason.CoordinateSchedule.raw_injective
#print axioms EffectiveMackeyGleason.CoordinateSchedule.raw_injective
#check EffectiveMackeyGleason.CoordinateSchedule.raw_separates
#print axioms EffectiveMackeyGleason.CoordinateSchedule.raw_separates
#check EffectiveMackeyGleason.CoordinateSchedule.smaller_iff
#print axioms EffectiveMackeyGleason.CoordinateSchedule.smaller_iff

audit_group_5
#check EffectiveMackeyGleason.CoordinateSchedule.cut_injective
#print axioms EffectiveMackeyGleason.CoordinateSchedule.cut_injective
#check EffectiveMackeyGleason.CoordinateSchedule.separates
#print axioms EffectiveMackeyGleason.CoordinateSchedule.separates
#check EffectiveMackeyGleason.CoordinateSchedule.take_card
#print axioms EffectiveMackeyGleason.CoordinateSchedule.take_card
#check EffectiveMackeyGleason.CoordinateSchedule.low_rows
#print axioms EffectiveMackeyGleason.CoordinateSchedule.low_rows
#check EffectiveMackeyGleason.CoordinateSchedule.split_three
#print axioms EffectiveMackeyGleason.CoordinateSchedule.split_three

audit_group_5
#check EffectiveMackeyGleason.CoordinateSchedule.three_rows
#print axioms EffectiveMackeyGleason.CoordinateSchedule.three_rows
#check EffectiveMackeyGleason.CoordinateSchedule.projector_empty
#print axioms EffectiveMackeyGleason.CoordinateSchedule.projector_empty
#check EffectiveMackeyGleason.CoordinateSchedule.projector_idempotent
#print axioms EffectiveMackeyGleason.CoordinateSchedule.projector_idempotent
#check EffectiveMackeyGleason.CoordinateSchedule.projectors_commute
#print axioms EffectiveMackeyGleason.CoordinateSchedule.projectors_commute
#check EffectiveMackeyGleason.CoordinateSchedule.commute_iff_entries
#print axioms EffectiveMackeyGleason.CoordinateSchedule.commute_iff_entries

audit_group_5
#check EffectiveMackeyGleason.CoordinateSchedule.commute_smaller_iff
#print axioms EffectiveMackeyGleason.CoordinateSchedule.commute_smaller_iff
#check EffectiveMackeyGleason.CoordinateSchedule.entry_zero
#print axioms EffectiveMackeyGleason.CoordinateSchedule.entry_zero
#check EffectiveMackeyGleason.CoordinateSchedule.diagonal_of_commute
#print axioms EffectiveMackeyGleason.CoordinateSchedule.diagonal_of_commute
#check EffectiveMackeyGleason.CoordinateSchedule.commute_iff_diagonal
#print axioms EffectiveMackeyGleason.CoordinateSchedule.commute_iff_diagonal
#check EffectiveMackeyGleason.CoordinateSchedule.raw_commute_iff_diagonal
#print axioms EffectiveMackeyGleason.CoordinateSchedule.raw_commute_iff_diagonal

audit_group_5
#check EMG.CornerPrice.doubling
#print axioms EMG.CornerPrice.doubling
#check EMG.CornerPrice.charge
#print axioms EMG.CornerPrice.charge
#check EMG.CornerPrice.mass_bound
#print axioms EMG.CornerPrice.mass_bound
#check EMG.CornerPrice.central_lower
#print axioms EMG.CornerPrice.central_lower
#check EMG.CornerPrice.deficit_step
#print axioms EMG.CornerPrice.deficit_step

audit_group_5
#check EMG.CornerPrice.distance_lower
#print axioms EMG.CornerPrice.distance_lower
#check EMG.CornerPrice.oscillation
#print axioms EMG.CornerPrice.oscillation
#check EMG.CornerPrice.cancel
#print axioms EMG.CornerPrice.cancel
#check EMG.CornerPrice.weights
#print axioms EMG.CornerPrice.weights
#check EMG.CornerPrice.average
#print axioms EMG.CornerPrice.average

audit_group_5
#check EMG.CornerPrice.binary_mass
#print axioms EMG.CornerPrice.binary_mass
#check EMG.CornerPrice.binary_bound
#print axioms EMG.CornerPrice.binary_bound
#check EMG.CornerPrice.terminal
#print axioms EMG.CornerPrice.terminal
#check EMG.CornerPrice.best_width
#print axioms EMG.CornerPrice.best_width
#check EMG.CornerPrice.width_exists
#print axioms EMG.CornerPrice.width_exists

audit_group_5
#check EMG.CornerPrice.split_lower_aux
#print axioms EMG.CornerPrice.split_lower_aux
#check EMG.CornerPrice.split_lower
#print axioms EMG.CornerPrice.split_lower
#check EMG.CornerPrice.osc_lower
#print axioms EMG.CornerPrice.osc_lower
#check EMG.CornerPrice.paste_fit
#print axioms EMG.CornerPrice.paste_fit
#check EMG.CornerPrice.paste
#print axioms EMG.CornerPrice.paste

audit_group_5
#check EMG.CornerPrice.glue
#print axioms EMG.CornerPrice.glue
#check EMG.CornerPrice.osc_upper
#print axioms EMG.CornerPrice.osc_upper
#check EMG.CornerPrice.swap
#print axioms EMG.CornerPrice.swap
#check EMG.CornerPrice.grid_center
#print axioms EMG.CornerPrice.grid_center
#check EMG.CornerPrice.split_upper
#print axioms EMG.CornerPrice.split_upper

audit_group_5
#check EMG.CornerPrice.expansion
#print axioms EMG.CornerPrice.expansion
#check EMG.CornerPrice.spectral_digits
#print axioms EMG.CornerPrice.spectral_digits
#check EMG.CornerPrice.hull_of_digits
#print axioms EMG.CornerPrice.hull_of_digits
#check EMG.CornerPrice.spectral_hull
#print axioms EMG.CornerPrice.spectral_hull
#check EMG.CornerPrice.midpoint
#print axioms EMG.CornerPrice.midpoint

audit_group_5
#check EMG.CornerPrice.uniform_lower
#print axioms EMG.CornerPrice.uniform_lower
#check EMG.CornerPrice.compact_box
#print axioms EMG.CornerPrice.compact_box
#check EMG.CornerPrice.box_mem
#print axioms EMG.CornerPrice.box_mem
#check EMG.CornerPrice.attain
#print axioms EMG.CornerPrice.attain
#check EMG.CornerPrice.balanced
#print axioms EMG.CornerPrice.balanced

audit_group_5
#check EMG.CornerPrice.table_lower
#print axioms EMG.CornerPrice.table_lower
#check EMG.CornerPrice.table_upper
#print axioms EMG.CornerPrice.table_upper
#check EMG.CornerPrice.Model.trivial
#print axioms EMG.CornerPrice.Model.trivial
#check EMG.CornerPrice.Model.residual
#print axioms EMG.CornerPrice.Model.residual
#check EMG.CornerPrice.Model.nonnegative
#print axioms EMG.CornerPrice.Model.nonnegative

audit_group_5
#check EMG.CornerPrice.Model.central_charge
#print axioms EMG.CornerPrice.Model.central_charge
#check EMG.CornerPrice.Model.mass_complement
#print axioms EMG.CornerPrice.Model.mass_complement
#check EMG.CornerPrice.Model.binary_trace
#print axioms EMG.CornerPrice.Model.binary_trace
#check EMG.CornerPrice.Model.total
#print axioms EMG.CornerPrice.Model.total
#check EMG.CornerPrice.Model.difference_trace
#print axioms EMG.CornerPrice.Model.difference_trace

audit_group_5
#check EMG.CornerPrice.Model.digit
#print axioms EMG.CornerPrice.Model.digit
#check EMG.Corners.maximalSelection
#print axioms EMG.Corners.maximalSelection
#check EMG.Corners.flip
#print axioms EMG.Corners.flip
#check EMG.Corners.selfOrtho
#print axioms EMG.Corners.selfOrtho
#check EMG.Corners.cMono
#print axioms EMG.Corners.cMono

audit_group_5
#check EMG.Corners.cBot
#print axioms EMG.Corners.cBot
#check EMG.Corners.cZero
#print axioms EMG.Corners.cZero
#check EMG.Corners.eqNonzero
#print axioms EMG.Corners.eqNonzero
#check EMG.Corners.embLe
#print axioms EMG.Corners.embLe
#check EMG.Corners.embEq
#print axioms EMG.Corners.embEq

audit_group_5
#check EMG.Corners.embTrans
#print axioms EMG.Corners.embTrans
#check EMG.Corners.embCut
#print axioms EMG.Corners.embCut
#check EMG.Corners.embAdd
#print axioms EMG.Corners.embAdd
#check EMG.Corners.bernsteinBelow
#print axioms EMG.Corners.bernsteinBelow
#check EMG.Corners.bernstein
#print axioms EMG.Corners.bernstein

audit_group_5
#check EMG.Corners.orthSup
#print axioms EMG.Corners.orthSup
#check EMG.Corners.cutOrtho
#print axioms EMG.Corners.cutOrtho
#check EMG.Corners.cutJoin
#print axioms EMG.Corners.cutJoin
#check EMG.Corners.cutZero
#print axioms EMG.Corners.cutZero
#check EMG.Corners.cutFull
#print axioms EMG.Corners.cutFull

audit_group_5
#check EMG.Corners.cutNZ
#print axioms EMG.Corners.cutNZ
#check EMG.Corners.exhausted
#print axioms EMG.Corners.exhausted
#check EMG.Corners.cutExhausted
#print axioms EMG.Corners.cutExhausted
#check EMG.Corners.maximalMatching
#print axioms EMG.Corners.maximalMatching
#check EMG.Corners.comparison
#print axioms EMG.Corners.comparison

audit_group_5
#check EMG.Corners.failedComparison
#print axioms EMG.Corners.failedComparison
#check EMG.Corners.abBelow
#print axioms EMG.Corners.abBelow
#check EMG.Corners.abFinite
#print axioms EMG.Corners.abFinite
#check EMG.Corners.abEmb
#print axioms EMG.Corners.abEmb
#check EMG.Corners.pairUp
#print axioms EMG.Corners.pairUp

audit_group_5
#check EMG.Corners.abNoPair
#print axioms EMG.Corners.abNoPair
#check EMG.Corners.localSplit
#print axioms EMG.Corners.localSplit
#check EMG.Corners.abDense
#print axioms EMG.Corners.abDense
#check EMG.Corners.residual
#print axioms EMG.Corners.residual
#check EMG.Corners.maximalPairs
#print axioms EMG.Corners.maximalPairs

audit_group_5
#check EMG.Corners.partitionOfMaximal
#print axioms EMG.Corners.partitionOfMaximal
#check EMG.Corners.supOrtho
#print axioms EMG.Corners.supOrtho
#check EMG.Corners.cutVanish
#print axioms EMG.Corners.cutVanish
#check EMG.Corners.vanishEq
#print axioms EMG.Corners.vanishEq
#check EMG.Corners.reserveTarget
#print axioms EMG.Corners.reserveTarget

audit_group_5
#check EMG.Corners.thirdCopies
#print axioms EMG.Corners.thirdCopies
#check EMG.Corners.partitionThird
#print axioms EMG.Corners.partitionThird
#check EMG.Corners.finiteBelow
#print axioms EMG.Corners.finiteBelow
#check EMG.Corners.finiteRigid
#print axioms EMG.Corners.finiteRigid
#check EMG.Corners.fullSplit
#print axioms EMG.Corners.fullSplit

audit_group_5
#check EMG.Corners.sumNat
#print axioms EMG.Corners.sumNat
#check EMG.Corners.finiteShift
#print axioms EMG.Corners.finiteShift
#check EMG.Corners.finiteDescent
#print axioms EMG.Corners.finiteDescent
#check EMG.Corners.finiteSmall
#print axioms EMG.Corners.finiteSmall
#check EMG.Corners.saturate
#print axioms EMG.Corners.saturate

audit_group_5
#check EMG.Corners.finiteLocalPairing
#print axioms EMG.Corners.finiteLocalPairing
#check EMG.Corners.finiteTransfer
#print axioms EMG.Corners.finiteTransfer
#check EMG.Corners.finiteEmb
#print axioms EMG.Corners.finiteEmb
#check EMG.Corners.finiteIntoLarge
#print axioms EMG.Corners.finiteIntoLarge
#check EMG.Corners.packTwo
#print axioms EMG.Corners.packTwo

audit_group_5
#check EMG.Corners.absorb
#print axioms EMG.Corners.absorb
#check EMG.Corners.infiniteSequence
#print axioms EMG.Corners.infiniteSequence
#check EMG.Corners.infiniteDoublePiece
#print axioms EMG.Corners.infiniteDoublePiece
#check EMG.Corners.largeCore
#print axioms EMG.Corners.largeCore
#check EMG.Corners.largeDoubles
#print axioms EMG.Corners.largeDoubles

audit_group_5
#check EMG.Corners.largeHalving
#print axioms EMG.Corners.largeHalving
#check EMG.Corners.sigmaEmbBelow
#print axioms EMG.Corners.sigmaEmbBelow
#check EMG.Corners.decompose
#print axioms EMG.Corners.decompose
#check EMG.Corners.countableCopies
#print axioms EMG.Corners.countableCopies
#check EMG.Corners.countablePack
#print axioms EMG.Corners.countablePack

audit_group_5
#check EMG.Corners.sigmaIntoLarge
#print axioms EMG.Corners.sigmaIntoLarge
#check EMG.Corners.cutSum
#print axioms EMG.Corners.cutSum
#check EMG.Corners.transfinitePack
#print axioms EMG.Corners.transfinitePack
#check EMG.Corners.shortCover
#print axioms EMG.Corners.shortCover
#check EMG.Corners.smallPrefix
#print axioms EMG.Corners.smallPrefix

audit_group_5
#check EMG.Corners.minimalPack
#print axioms EMG.Corners.minimalPack
#check EMG.Corners.infiniteLocalPairing
#print axioms EMG.Corners.infiniteLocalPairing
#check EMG.Corners.residualCorner
#print axioms EMG.Corners.residualCorner
#check EMG.Corners.maximalPartition
#print axioms EMG.Corners.maximalPartition
#check EMG.Corners.masaHalving
#print axioms EMG.Corners.masaHalving

audit_group_5
#check EMG.Corners.twoThirdCopies
#print axioms EMG.Corners.twoThirdCopies
#check EMG.Cylinder.site_mul
#print axioms EMG.Cylinder.site_mul
#check EMG.Cylinder.site_add
#print axioms EMG.Cylinder.site_add
#check EMG.Cylinder.site_one
#print axioms EMG.Cylinder.site_one
#check EMG.Cylinder.site_comm
#print axioms EMG.Cylinder.site_comm

audit_group_5
#check EMG.Cylinder.bit_projection
#print axioms EMG.Cylinder.bit_projection
#check EMG.Cylinder.half
#print axioms EMG.Cylinder.half
#check EMG.Cylinder.block_mem
#print axioms EMG.Cylinder.block_mem
#check EMG.Cylinder.block_trace
#print axioms EMG.Cylinder.block_trace
#check EMG.Cylinder.mass
#print axioms EMG.Cylinder.mass

audit_group_5
#check EMG.Cylinder.independent
#print axioms EMG.Cylinder.independent
#check EMG.Cylinder.product
#print axioms EMG.Cylinder.product
#check EMG.Cylinder.complement
#print axioms EMG.Cylinder.complement
#check EMG.Cylinder.event_projection
#print axioms EMG.Cylinder.event_projection
#check EMG.Cylinder.bits_commute
#print axioms EMG.Cylinder.bits_commute

audit_group_5
#check EMG.Cylinder.events_commute
#print axioms EMG.Cylinder.events_commute
#check EMG.Cylinder.join_comm
#print axioms EMG.Cylinder.join_comm
#check EMG.Cylinder.join_projection
#print axioms EMG.Cylinder.join_projection
#check EMG.Cylinder.join_cover
#print axioms EMG.Cylinder.join_cover
#check EMG.Cylinder.trace_nonneg
#print axioms EMG.Cylinder.trace_nonneg

audit_group_5
#check EMG.Cylinder.join_step
#print axioms EMG.Cylinder.join_step
#check EMG.Cylinder.positive_upper
#print axioms EMG.Cylinder.positive_upper
#check EMG.Cylinder.positive_norm
#print axioms EMG.Cylinder.positive_norm
#check EMG.Cylinder.sand_apply
#print axioms EMG.Cylinder.sand_apply
#check EMG.Cylinder.sand_bound
#print axioms EMG.Cylinder.sand_bound

audit_group_5
#check EMG.Cylinder.compress
#print axioms EMG.Cylinder.compress
#check EMG.Cylinder.order_unit
#print axioms EMG.Cylinder.order_unit
#check EMG.Cylinder.projection_cone
#print axioms EMG.Cylinder.projection_cone
#check EMG.Cylinder.compress_bound
#print axioms EMG.Cylinder.compress_bound
#check EMG.Cylinder.join_increasing
#print axioms EMG.Cylinder.join_increasing

audit_group_5
#check EMG.Cylinder.join_below
#print axioms EMG.Cylinder.join_below
#check EMG.Cylinder.below_trans
#print axioms EMG.Cylinder.below_trans
#check EMG.Cylinder.tails
#print axioms EMG.Cylinder.tails
#check EMG.Cylinder.zero_traceDual
#print axioms EMG.Cylinder.zero_traceDual
#check EMG.Cylinder.projection_le
#print axioms EMG.Cylinder.projection_le

audit_group_5
#check EMG.Cylinder.density_null
#print axioms EMG.Cylinder.density_null
#check EMG.Cylinder.obstruction
#print axioms EMG.Cylinder.obstruction
#check EMG.Cylinder.reverse_product
#print axioms EMG.Cylinder.reverse_product
#check EMG.Cylinder.gap
#print axioms EMG.Cylinder.gap
#check EMG.Cylinder.order_obstruction
#print axioms EMG.Cylinder.order_obstruction

audit_group_5
#check EMG.Cylinder.zeros_projection
#print axioms EMG.Cylinder.zeros_projection
#check EMG.Cylinder.zeros_down
#print axioms EMG.Cylinder.zeros_down
#check EMG.Cylinder.zeros_trace
#print axioms EMG.Cylinder.zeros_trace
#check EMG.Cylinder.vanish_right
#print axioms EMG.Cylinder.vanish_right
#check EMG.Cylinder.disjoint_prefix
#print axioms EMG.Cylinder.disjoint_prefix

audit_group_5
#check EMG.Cylinder.thirds_step
#print axioms EMG.Cylinder.thirds_step
#check EMG.Cylinder.thirds_projection
#print axioms EMG.Cylinder.thirds_projection
#check EMG.Cylinder.thirds_trace
#print axioms EMG.Cylinder.thirds_trace
#check EMG.Cylinder.third_exists
#print axioms EMG.Cylinder.third_exists
#check EMG.DartPorts.port_bijective
#print axioms EMG.DartPorts.port_bijective

audit_group_5
#check EMG.DartPorts.port_sum
#print axioms EMG.DartPorts.port_sum
#check EMG.DartPorts.port_energy
#print axioms EMG.DartPorts.port_energy
#check EMG.DartPorts.gap_of_centered
#print axioms EMG.DartPorts.gap_of_centered
#check EMG.DartPorts.gap_of_adjacency
#print axioms EMG.DartPorts.gap_of_adjacency
#check EMG.DartPorts.gap_reindex
#print axioms EMG.DartPorts.gap_reindex

audit_group_5
#check EMG.DartPorts.indexed_ports
#print axioms EMG.DartPorts.indexed_ports
#check EMG.SharpCapacity.gap_eq_ramanujan
#print axioms EMG.SharpCapacity.gap_eq_ramanujan
#check EMG.SharpCapacity.ramanujan_ports
#print axioms EMG.SharpCapacity.ramanujan_ports
#check EMG.SharpCapacity.expanders
#print axioms EMG.SharpCapacity.expanders
#check EMG.SharpCapacity.linearization_of_transport
#print axioms EMG.SharpCapacity.linearization_of_transport

audit_group_5
#check EMG.Differential.wave_sq
#print axioms EMG.Differential.wave_sq
#check EMG.Differential.tau_add
#print axioms EMG.Differential.tau_add
#check EMG.Differential.tau_comm
#print axioms EMG.Differential.tau_comm
#check EMG.Differential.tau_star
#print axioms EMG.Differential.tau_star
#check EMG.Differential.tau_pos
#print axioms EMG.Differential.tau_pos

audit_group_5
#check EMG.Differential.diag_star
#print axioms EMG.Differential.diag_star
#check EMG.Differential.diag_sq
#print axioms EMG.Differential.diag_sq
#check EMG.Differential.tau_diag
#print axioms EMG.Differential.tau_diag
#check EMG.Differential.entry_pos
#print axioms EMG.Differential.entry_pos
#check EMG.Differential.atomic_int
#print axioms EMG.Differential.atomic_int

audit_group_5
#check EMG.Differential.atomic_eval
#print axioms EMG.Differential.atomic_eval
#check EMG.Differential.profile
#print axioms EMG.Differential.profile
#check EMG.Differential.trace_cs
#print axioms EMG.Differential.trace_cs
#check EMG.Differential.mixed_cs
#print axioms EMG.Differential.mixed_cs
#check EMG.Differential.harmonic_symm
#print axioms EMG.Differential.harmonic_symm

audit_group_5
#check EMG.Differential.wave_integrable
#print axioms EMG.Differential.wave_integrable
#check EMG.Differential.mix_sub
#print axioms EMG.Differential.mix_sub
#check EMG.Differential.mix_star
#print axioms EMG.Differential.mix_star
#check EMG.Differential.mix_trace
#print axioms EMG.Differential.mix_trace
#check EMG.Differential.pulse_trace
#print axioms EMG.Differential.pulse_trace

audit_group_5
#check EMG.Differential.mixed_total
#print axioms EMG.Differential.mixed_total
#check EMG.Differential.kernel_value
#print axioms EMG.Differential.kernel_value
#check EMG.Differential.parts_add
#print axioms EMG.Differential.parts_add
#check EMG.Differential.parts_sub
#print axioms EMG.Differential.parts_sub
#check EMG.Differential.slope_formula
#print axioms EMG.Differential.slope_formula

audit_group_5
#check EMG.Differential.diff_formula
#print axioms EMG.Differential.diff_formula
#check EMG.Differential.diff_trace
#print axioms EMG.Differential.diff_trace
#check EMG.Differential.scalar_continuous
#print axioms EMG.Differential.scalar_continuous
#check EMG.Differential.potential_scalar
#print axioms EMG.Differential.potential_scalar
#check EMG.Differential.potential_derivative
#print axioms EMG.Differential.potential_derivative

audit_group_5
#check EMG.Differential.square_scalar
#print axioms EMG.Differential.square_scalar
#check EMG.Differential.rot_mul
#print axioms EMG.Differential.rot_mul
#check EMG.Differential.uu
#print axioms EMG.Differential.uu
#check EMG.Differential.su
#print axioms EMG.Differential.su
#check EMG.Differential.back_rot
#print axioms EMG.Differential.back_rot

audit_group_5
#check EMG.Differential.rot_back
#print axioms EMG.Differential.rot_back
#check EMG.Differential.rot_inj
#print axioms EMG.Differential.rot_inj
#check EMG.Differential.spectral
#print axioms EMG.Differential.spectral
#check EMG.Differential.intertwine
#print axioms EMG.Differential.intertwine
#check EMG.Differential.fc_rot
#print axioms EMG.Differential.fc_rot

audit_group_5
#check EMG.Differential.compactU
#print axioms EMG.Differential.compactU
#check EMG.Differential.continuous_fc
#print axioms EMG.Differential.continuous_fc
#check EMG.Differential.rot_sub
#print axioms EMG.Differential.rot_sub
#check EMG.Differential.rot_smul
#print axioms EMG.Differential.rot_smul
#check EMG.Differential.rot_one
#print axioms EMG.Differential.rot_one

audit_group_5
#check EMG.Differential.fc_basic
#print axioms EMG.Differential.fc_basic
#check EMG.Differential.fc_diff
#print axioms EMG.Differential.fc_diff
#check EMG.Differential.fc_column
#print axioms EMG.Differential.fc_column
#check EMG.Differential.tau_rot
#print axioms EMG.Differential.tau_rot
#check EMG.Differential.tau_smul
#print axioms EMG.Differential.tau_smul

audit_group_5
#check EMG.Differential.tau_sub
#print axioms EMG.Differential.tau_sub
#check EMG.Differential.trace_derivative
#print axioms EMG.Differential.trace_derivative
#check EMG.Differential.rot_add
#print axioms EMG.Differential.rot_add
#check EMG.Differential.rot_star
#print axioms EMG.Differential.rot_star
#check EMG.Differential.fc_star
#print axioms EMG.Differential.fc_star

audit_group_5
#check EMG.Differential.fc_product
#print axioms EMG.Differential.fc_product
#check EMG.Differential.fc_self
#print axioms EMG.Differential.fc_self
#check EMG.Differential.fc_sum
#print axioms EMG.Differential.fc_sum
#check EMG.Differential.fc_split
#print axioms EMG.Differential.fc_split
#check EMG.Differential.sgn_prod
#print axioms EMG.Differential.sgn_prod

audit_group_5
#check EMG.Differential.sgn_comm
#print axioms EMG.Differential.sgn_comm
#check EMG.Differential.sgn_unit
#print axioms EMG.Differential.sgn_unit
#check EMG.Differential.rotated_unit
#print axioms EMG.Differential.rotated_unit
#check EMG.Differential.factor_sq
#print axioms EMG.Differential.factor_sq
#check EMG.Differential.factor_trace
#print axioms EMG.Differential.factor_trace

audit_group_5
#check EMG.Differential.reindex_value
#print axioms EMG.Differential.reindex_value
#check EMG.Differential.spectralKernel_value
#print axioms EMG.Differential.spectralKernel_value
#check EMG.Differential.kernel_difference
#print axioms EMG.Differential.kernel_difference
#check EMG.Differential.signed_derivative
#print axioms EMG.Differential.signed_derivative
#check EMG.Dilation.isometry
#print axioms EMG.Dilation.isometry

audit_group_5
#check EMG.Dilation.self
#print axioms EMG.Dilation.self
#check EMG.Dilation.product
#print axioms EMG.Dilation.product
#check EMG.Dilation.idempotent
#print axioms EMG.Dilation.idempotent
#check EMG.Dilation.orthogonal
#print axioms EMG.Dilation.orthogonal
#check EMG.Dilation.top_corner
#print axioms EMG.Dilation.top_corner

audit_group_5
#check EMG.Dilation.common_corner
#print axioms EMG.Dilation.common_corner
#check EMG.TracialCut.hull_bound
#print axioms EMG.TracialCut.hull_bound
#check EMG.TracialCut.central_tuple
#print axioms EMG.TracialCut.central_tuple
#check EMG.TracialCut.simultaneous_bound
#print axioms EMG.TracialCut.simultaneous_bound
#check EMG.TracialCut.common_gain
#print axioms EMG.TracialCut.common_gain

audit_group_5
#check EMG.DualSpectral.part_pos
#print axioms EMG.DualSpectral.part_pos
#check EMG.DualSpectral.part_neg
#print axioms EMG.DualSpectral.part_neg
#check EMG.DualSpectral.pair_eq
#print axioms EMG.DualSpectral.pair_eq
#check EMG.DualSpectral.rep_sum
#print axioms EMG.DualSpectral.rep_sum
#check EMG.DualSpectral.tested
#print axioms EMG.DualSpectral.tested

audit_group_5
#check EMG.DualSpectral.test_derivative
#print axioms EMG.DualSpectral.test_derivative
#check EMG.DualSpectral.full_transport
#print axioms EMG.DualSpectral.full_transport
#check EMG.DualSpectral.density_tau
#print axioms EMG.DualSpectral.density_tau
#check EMG.DualSpectral.positive
#print axioms EMG.DualSpectral.positive
#check EMG.DualSpectral.derivative
#print axioms EMG.DualSpectral.derivative

audit_group_5
#check EMG.DualSpectral.herm
#print axioms EMG.DualSpectral.herm
#check EMG.DualSpectral.diag_star
#print axioms EMG.DualSpectral.diag_star
#check EMG.DualSpectral.rep_lift
#print axioms EMG.DualSpectral.rep_lift
#check EMG.DualSpectral.rotate
#print axioms EMG.DualSpectral.rotate
#check EMG.DualSpectral.trace_pair
#print axioms EMG.DualSpectral.trace_pair

audit_group_5
#check EMG.DualSpectral.rotated_pair
#print axioms EMG.DualSpectral.rotated_pair
#check EMG.DualSpectral.entry_bound
#print axioms EMG.DualSpectral.entry_bound
#check EMG.DualSpectral.polar_abs
#print axioms EMG.DualSpectral.polar_abs
#check EMG.DualSpectral.sign_unitary
#print axioms EMG.DualSpectral.sign_unitary
#check EMG.DualSpectral.contractive
#print axioms EMG.DualSpectral.contractive

audit_group_5
#check EMG.DualSpectral.dual_norm
#print axioms EMG.DualSpectral.dual_norm
#check EMG.DualSpectral.mass
#print axioms EMG.DualSpectral.mass
#check EMG.DualSpectral.inverse
#print axioms EMG.DualSpectral.inverse
#check EMG.DualSpectral.split
#print axioms EMG.DualSpectral.split
#check EMG.Sync.distance
#print axioms EMG.Sync.distance

audit_group_5
#check EMG.Sync.finite
#print axioms EMG.Sync.finite
#check EMG.Sync.low
#print axioms EMG.Sync.low
#check EMG.Sync.residual
#print axioms EMG.Sync.residual
#check EMG.Sync.fit_finite
#print axioms EMG.Sync.fit_finite
#check EMG.Sync.fit_low
#print axioms EMG.Sync.fit_low

audit_group_5
#check EMG.FinitePlane.extend_subspace
#print axioms EMG.FinitePlane.extend_subspace
#check EMG.FinitePlane.chart_of_triple
#print axioms EMG.FinitePlane.chart_of_triple
#check EMG.FinitePlane.chart_gram
#print axioms EMG.FinitePlane.chart_gram
#check EMG.FinitePlane.frameHom_injective
#print axioms EMG.FinitePlane.frameHom_injective
#check EMG.FinitePlane.frameHom_ray
#print axioms EMG.FinitePlane.frameHom_ray

audit_group_5
#check EMG.FinitePlane.ray_trace_unit
#print axioms EMG.FinitePlane.ray_trace_unit
#check EMG.FinitePlane.ray_square_unit
#print axioms EMG.FinitePlane.ray_square_unit
#check EMG.FinitePlane.chart_unit_fit
#print axioms EMG.FinitePlane.chart_unit_fit
#check EMG.FinitePlane.form_real_smul
#print axioms EMG.FinitePlane.form_real_smul
#check EMG.FinitePlane.rayExtension_unit
#print axioms EMG.FinitePlane.rayExtension_unit

audit_group_5
#check EMG.FinitePlane.local_to_quadratic
#print axioms EMG.FinitePlane.local_to_quadratic
#check EMG.homog_zero
#print axioms EMG.homog_zero
#check EMG.homog_neg
#print axioms EMG.homog_neg
#check EMG.ball_growth
#print axioms EMG.ball_growth
#check EMG.max_to_quasi
#print axioms EMG.max_to_quasi

audit_group_5
#check EMG.restrict_fit
#print axioms EMG.restrict_fit
#check EMG.qg_of_kzero
#print axioms EMG.qg_of_kzero
#check EMG.binary_peeling
#print axioms EMG.binary_peeling
#check EMG.residual_growth
#print axioms EMG.residual_growth
#check EMG.kzero_of_qg
#print axioms EMG.kzero_of_qg

audit_group_5
#check EMG.qg_iff_kzero
#print axioms EMG.qg_iff_kzero
#check EMG.Exception.charge_zero
#print axioms EMG.Exception.charge_zero
#check EMG.Exception.charge_one
#print axioms EMG.Exception.charge_one
#check EMG.Exception.charge_E
#print axioms EMG.Exception.charge_E
#check EMG.Exception.charge_F
#print axioms EMG.Exception.charge_F

audit_group_5
#check EMG.Exception.complement
#print axioms EMG.Exception.complement
#check EMG.Exception.coordinate_orthogonal
#print axioms EMG.Exception.coordinate_orthogonal
#check EMG.Exception.proj_F
#print axioms EMG.Exception.proj_F
#check EMG.Exception.diagonal_entries
#print axioms EMG.Exception.diagonal_entries
#check EMG.Exception.charge_bound
#print axioms EMG.Exception.charge_bound

audit_group_5
#check EMG.Exception.charge_support
#print axioms EMG.Exception.charge_support
#check EMG.Exception.charge_vanish
#print axioms EMG.Exception.charge_vanish
#check EMG.Exception.commuting_add
#print axioms EMG.Exception.commuting_add
#check EMG.Exception.reverse_orthogonal
#print axioms EMG.Exception.reverse_orthogonal
#check EMG.Exception.orthogonal_sum
#print axioms EMG.Exception.orthogonal_sum

audit_group_5
#check EMG.Exception.exact_add
#print axioms EMG.Exception.exact_add
#check EMG.Exception.denominator_pos
#print axioms EMG.Exception.denominator_pos
#check EMG.Exception.proj_line
#print axioms EMG.Exception.proj_line
#check EMG.Exception.line_zero
#print axioms EMG.Exception.line_zero
#check EMG.Exception.proj_E
#print axioms EMG.Exception.proj_E

audit_group_5
#check EMG.Exception.charge_line
#print axioms EMG.Exception.charge_line
#check EMG.Exception.continuous_line
#print axioms EMG.Exception.continuous_line
#check EMG.Exception.line_limit
#print axioms EMG.Exception.line_limit
#check EMG.Exception.charge_limit
#print axioms EMG.Exception.charge_limit
#check EMG.Exception.discontinuous
#print axioms EMG.Exception.discontinuous

audit_group_5
#check EMG.Exception.finite_relation
#print axioms EMG.Exception.finite_relation
#check EMG.Exception.no_additive_extension
#print axioms EMG.Exception.no_additive_extension
#check EMG.Exception.no_linear_extension
#print axioms EMG.Exception.no_linear_extension
#check EMG.Exception.continuous_error_lower_bound
#print axioms EMG.Exception.continuous_error_lower_bound
#check EMG.Exception.dual_error_lower_bound
#print axioms EMG.Exception.dual_error_lower_bound

audit_group_5
#check EMG.Exception.counterexample
#print axioms EMG.Exception.counterexample
#check EMG.Jordan.orthogonal_equation
#print axioms EMG.Jordan.orthogonal_equation
#check EMG.Jordan.central_iff
#print axioms EMG.Jordan.central_iff
#check EMG.Jordan.reverse_word
#print axioms EMG.Jordan.reverse_word
#check EMG.Jordan.reversible_span
#print axioms EMG.Jordan.reversible_span

audit_group_5
#check EMG.Jordan.reversible_closure
#print axioms EMG.Jordan.reversible_closure
#check EMG.Jordan.selectCompact
#print axioms EMG.Jordan.selectCompact
#check EMG.Jordan.direction
#print axioms EMG.Jordan.direction
#check EMG.Jordan.rowHalf
#print axioms EMG.Jordan.rowHalf
#check EMG.Jordan.ProjectionRows.half
#print axioms EMG.Jordan.ProjectionRows.half

audit_group_5
#check EMG.Jordan.ProjectionRows.pivot
#print axioms EMG.Jordan.ProjectionRows.pivot
#check EMG.Jordan.solveEdge
#print axioms EMG.Jordan.solveEdge
#check EMG.Jordan.ProjectionRows.phases
#print axioms EMG.Jordan.ProjectionRows.phases
#check EMG.Jordan.continuousFrame
#print axioms EMG.Jordan.continuousFrame
#check EMG.Jordan.minimalCover
#print axioms EMG.Jordan.minimalCover

audit_group_5
#check EMG.Jordan.stoneanProjective
#print axioms EMG.Jordan.stoneanProjective
#check EMG.Jordan.polar
#print axioms EMG.Jordan.polar
#check EMG.Jordan.Composition.cancel
#print axioms EMG.Jordan.Composition.cancel
#check EMG.Jordan.Composition.imaginaryUnit
#print axioms EMG.Jordan.Composition.imaginaryUnit
#check EMG.Jordan.Composition.complexPair
#print axioms EMG.Jordan.Composition.complexPair

audit_group_5
#check EMG.Jordan.projectionRowsOfMatrix
#print axioms EMG.Jordan.projectionRowsOfMatrix
#check EMG.Jordan.Composition.real_of_fixed
#print axioms EMG.Jordan.Composition.real_of_fixed
#check EMG.Jordan.matrixFrame
#print axioms EMG.Jordan.matrixFrame
#check EMG.Jordan.liftStar
#print axioms EMG.Jordan.liftStar
#check EMG.Jordan.transport.add
#print axioms EMG.Jordan.transport.add

audit_group_5
#check EMG.Jordan.transport.smul
#print axioms EMG.Jordan.transport.smul
#check EMG.Jordan.transport.mul
#print axioms EMG.Jordan.transport.mul
#check EMG.Jordan.transport.hermitian
#print axioms EMG.Jordan.transport.hermitian
#check EMG.Jordan.transport.injective
#print axioms EMG.Jordan.transport.injective
#check EMG.Jordan.transport.diagonal
#print axioms EMG.Jordan.transport.diagonal

audit_group_5
#check EMG.Jordan.transport.jordan
#print axioms EMG.Jordan.transport.jordan
#check EMG.Jordan.centralClosure
#print axioms EMG.Jordan.centralClosure
#check EMG.Jordan.cornerFlip
#print axioms EMG.Jordan.cornerFlip
#check EMG.Jordan.Spin.bounded
#print axioms EMG.Jordan.Spin.bounded
#check EMG.Jordan.Spin.classify
#print axioms EMG.Jordan.Spin.classify

audit_group_5
#check EMG.Jordan.Spin.ofUnit
#print axioms EMG.Jordan.Spin.ofUnit
#check EMG.Jordan.Spin.exactAdd
#print axioms EMG.Jordan.Spin.exactAdd
#check EMG.Jordan.Spin.lowerBound
#print axioms EMG.Jordan.Spin.lowerBound
#check EMG.Jordan.Spin.counterexample
#print axioms EMG.Jordan.Spin.counterexample
#check EMG.Jordan.PlaneCoordinates.mask
#print axioms EMG.Jordan.PlaneCoordinates.mask

audit_group_5
#check EMG.Jordan.PlaneCoordinates.contract
#print axioms EMG.Jordan.PlaneCoordinates.contract
#check EMG.Jordan.PlaneCoordinates.recombine
#print axioms EMG.Jordan.PlaneCoordinates.recombine
#check EMG.Jordan.PlaneCoordinates.split
#print axioms EMG.Jordan.PlaneCoordinates.split
#check EMG.Jordan.PlaneCoordinates.small
#print axioms EMG.Jordan.PlaneCoordinates.small
#check EMG.Jordan.PlaneCoordinates.two
#print axioms EMG.Jordan.PlaneCoordinates.two

audit_group_5
#check EMG.Realize.difference
#print axioms EMG.Realize.difference
#check EMG.Realize.supports
#print axioms EMG.Realize.supports
#check EMG.Realize.symmetry_cut
#print axioms EMG.Realize.symmetry_cut
#check EMG.Realize.matrix_swaps
#print axioms EMG.Realize.matrix_swaps
#check EMG.Realize.one_on_support
#print axioms EMG.Realize.one_on_support

audit_group_5
#check EMG.Realize.link_star
#print axioms EMG.Realize.link_star
#check EMG.Realize.link_range
#print axioms EMG.Realize.link_range
#check EMG.Realize.bridge_star
#print axioms EMG.Realize.bridge_star
#check EMG.Realize.bridge_range
#print axioms EMG.Realize.bridge_range
#check EMG.Realize.equivalent
#print axioms EMG.Realize.equivalent

audit_group_5
#check EMG.TracialCut.sides_proj
#print axioms EMG.TracialCut.sides_proj
#check EMG.TracialCut.sides_mass
#print axioms EMG.TracialCut.sides_mass
#check EMG.TracialCut.two_corners
#print axioms EMG.TracialCut.two_corners
#check EMG.TracialCut.one_step
#print axioms EMG.TracialCut.one_step
#check EMG.Fields.subtract_data
#print axioms EMG.Fields.subtract_data

audit_group_5
#check EMG.Fields.cut_error
#print axioms EMG.Fields.cut_error
#check EMG.Fields.axis_data
#print axioms EMG.Fields.axis_data
#check EMG.Fields.correction_axis
#print axioms EMG.Fields.correction_axis
#check EMG.Fields.common_correction
#print axioms EMG.Fields.common_correction
#check EMG.Fields.compact_candidates
#print axioms EMG.Fields.compact_candidates

audit_group_5
#check EMG.Fields.candidate_of_fit
#print axioms EMG.Fields.candidate_of_fit
#check EMG.Fields.best_exists
#print axioms EMG.Fields.best_exists
#check EMG.Fields.unrestricted_slices
#print axioms EMG.Fields.unrestricted_slices
#check EMG.Fields.restricted_slices
#print axioms EMG.Fields.restricted_slices
#check EMG.Fields.frame_defect
#print axioms EMG.Fields.frame_defect

audit_group_5
#check EMG.Fields.copy_fit
#print axioms EMG.Fields.copy_fit
#check EMG.Fields.leg_estimate
#print axioms EMG.Fields.leg_estimate
#check EMG.Fields.two_leg_estimate
#print axioms EMG.Fields.two_leg_estimate
#check EMG.Fields.product_estimate
#print axioms EMG.Fields.product_estimate
#check EMG.Fields.grid_products
#print axioms EMG.Fields.grid_products

audit_group_5
#check EMG.Fields.ray_modulus
#print axioms EMG.Fields.ray_modulus
#check EMG.Fields.rank_one_estimate
#print axioms EMG.Fields.rank_one_estimate
#check EMG.Fields.unit_estimate
#print axioms EMG.Fields.unit_estimate
#check EMG.Fields.rank_two_estimate
#print axioms EMG.Fields.rank_two_estimate
#check EMG.Fields.field_estimate
#print axioms EMG.Fields.field_estimate

audit_group_5
#check EMG.Fields.net_input
#print axioms EMG.Fields.net_input
#check EMG.Fields.field_fit
#print axioms EMG.Fields.field_fit
#check EMG.Fields.charge_sum
#print axioms EMG.Fields.charge_sum
#check EMG.Fields.charge_variation
#print axioms EMG.Fields.charge_variation
#check EMG.Fields.finite_charge_fit
#print axioms EMG.Fields.finite_charge_fit

audit_group_5
#check EMG.Fields.extend_charge
#print axioms EMG.Fields.extend_charge
#check EMG.Fields.boolean_fit
#print axioms EMG.Fields.boolean_fit
#check EMG.Fields.net_input_of_charge
#print axioms EMG.Fields.net_input_of_charge
#check EMG.Final.spectral
#print axioms EMG.Final.spectral
#check EMG.Final.global_fit
#print axioms EMG.Final.global_fit

audit_group_5
#check EMG.Final.theorem_of_bands
#print axioms EMG.Final.theorem_of_bands
#check EMG.Final.complex_unrestricted
#print axioms EMG.Final.complex_unrestricted
#check EMG.Final.complex_local_borel
#print axioms EMG.Final.complex_local_borel
#check EMG.Final.real_unrestricted
#print axioms EMG.Final.real_unrestricted
#check EMG.Final.real_local_borel
#print axioms EMG.Final.real_local_borel

audit_group_5
#check EMG.Final.local_costs
#print axioms EMG.Final.local_costs
#check EMG.Final.row_costs
#print axioms EMG.Final.row_costs
#check EMG.Final.low_costs
#print axioms EMG.Final.low_costs
#check EMG.Final.contractions
#print axioms EMG.Final.contractions
#check EMG.Final.ceiling
#print axioms EMG.Final.ceiling

audit_group_5
#check EMG.Final.large_cost
#print axioms EMG.Final.large_cost
#check EMG.Final.combined
#print axioms EMG.Final.combined
#check EMG.Final.jordan_costs
#print axioms EMG.Final.jordan_costs
#check EMG.Final.jordan
#print axioms EMG.Final.jordan
#check EMG.Final.jordan_unrestricted
#print axioms EMG.Final.jordan_unrestricted

audit_group_5
#check EMG.Final.jordan_local_borel
#print axioms EMG.Final.jordan_local_borel
#check EffectiveMackeyGleason.FineGrid.checked_rows
#print axioms EffectiveMackeyGleason.FineGrid.checked_rows
#check EffectiveMackeyGleason.FineGrid.rows0to16
#print axioms EffectiveMackeyGleason.FineGrid.rows0to16
#check EffectiveMackeyGleason.FineGrid.rows16to32
#print axioms EffectiveMackeyGleason.FineGrid.rows16to32
#check EffectiveMackeyGleason.FineGrid.rows0to32
#print axioms EffectiveMackeyGleason.FineGrid.rows0to32

audit_group_5
#check EffectiveMackeyGleason.FineGrid.rows32to48
#print axioms EffectiveMackeyGleason.FineGrid.rows32to48
#check EffectiveMackeyGleason.FineGrid.rows48to64
#print axioms EffectiveMackeyGleason.FineGrid.rows48to64
#check EffectiveMackeyGleason.FineGrid.rows32to64
#print axioms EffectiveMackeyGleason.FineGrid.rows32to64
#check EffectiveMackeyGleason.FineGrid.rows0to64
#print axioms EffectiveMackeyGleason.FineGrid.rows0to64
#check EffectiveMackeyGleason.FineGrid.rows64to80
#print axioms EffectiveMackeyGleason.FineGrid.rows64to80

audit_group_5
#check EffectiveMackeyGleason.FineGrid.rows80to96
#print axioms EffectiveMackeyGleason.FineGrid.rows80to96
#check EffectiveMackeyGleason.FineGrid.rows64to96
#print axioms EffectiveMackeyGleason.FineGrid.rows64to96
#check EffectiveMackeyGleason.FineGrid.rows96to112
#print axioms EffectiveMackeyGleason.FineGrid.rows96to112
#check EffectiveMackeyGleason.FineGrid.rows112to128
#print axioms EffectiveMackeyGleason.FineGrid.rows112to128
#check EffectiveMackeyGleason.FineGrid.rows96to128
#print axioms EffectiveMackeyGleason.FineGrid.rows96to128

audit_group_5
#check EffectiveMackeyGleason.FineGrid.rows64to128
#print axioms EffectiveMackeyGleason.FineGrid.rows64to128
#check EffectiveMackeyGleason.FineGrid.rows0to128
#print axioms EffectiveMackeyGleason.FineGrid.rows0to128
#check EffectiveMackeyGleason.FineGrid.rows128to144
#print axioms EffectiveMackeyGleason.FineGrid.rows128to144
#check EffectiveMackeyGleason.FineGrid.rows144to160
#print axioms EffectiveMackeyGleason.FineGrid.rows144to160
#check EffectiveMackeyGleason.FineGrid.rows128to160
#print axioms EffectiveMackeyGleason.FineGrid.rows128to160

audit_group_5
#check EffectiveMackeyGleason.FineGrid.rows160to176
#print axioms EffectiveMackeyGleason.FineGrid.rows160to176
#check EffectiveMackeyGleason.FineGrid.rows176to192
#print axioms EffectiveMackeyGleason.FineGrid.rows176to192
#check EffectiveMackeyGleason.FineGrid.rows160to192
#print axioms EffectiveMackeyGleason.FineGrid.rows160to192
#check EffectiveMackeyGleason.FineGrid.rows128to192
#print axioms EffectiveMackeyGleason.FineGrid.rows128to192
#check EffectiveMackeyGleason.FineGrid.rows192to208
#print axioms EffectiveMackeyGleason.FineGrid.rows192to208

audit_group_5
#check EffectiveMackeyGleason.FineGrid.rows208to224
#print axioms EffectiveMackeyGleason.FineGrid.rows208to224
#check EffectiveMackeyGleason.FineGrid.rows192to224
#print axioms EffectiveMackeyGleason.FineGrid.rows192to224
#check EffectiveMackeyGleason.FineGrid.rows224to240
#print axioms EffectiveMackeyGleason.FineGrid.rows224to240
#check EffectiveMackeyGleason.FineGrid.rows240to256
#print axioms EffectiveMackeyGleason.FineGrid.rows240to256
#check EffectiveMackeyGleason.FineGrid.rows224to256
#print axioms EffectiveMackeyGleason.FineGrid.rows224to256

audit_group_5
#check EffectiveMackeyGleason.FineGrid.rows192to256
#print axioms EffectiveMackeyGleason.FineGrid.rows192to256
#check EffectiveMackeyGleason.FineGrid.rows128to256
#print axioms EffectiveMackeyGleason.FineGrid.rows128to256
#check EffectiveMackeyGleason.FineGrid.rows0to256
#print axioms EffectiveMackeyGleason.FineGrid.rows0to256
#check EffectiveMackeyGleason.FineGrid.rows256to272
#print axioms EffectiveMackeyGleason.FineGrid.rows256to272
#check EffectiveMackeyGleason.FineGrid.rows272to288
#print axioms EffectiveMackeyGleason.FineGrid.rows272to288

audit_group_5
#check EffectiveMackeyGleason.FineGrid.rows256to288
#print axioms EffectiveMackeyGleason.FineGrid.rows256to288
#check EffectiveMackeyGleason.FineGrid.rows288to304
#print axioms EffectiveMackeyGleason.FineGrid.rows288to304
#check EffectiveMackeyGleason.FineGrid.rows304to320
#print axioms EffectiveMackeyGleason.FineGrid.rows304to320
#check EffectiveMackeyGleason.FineGrid.rows288to320
#print axioms EffectiveMackeyGleason.FineGrid.rows288to320
#check EffectiveMackeyGleason.FineGrid.rows256to320
#print axioms EffectiveMackeyGleason.FineGrid.rows256to320

audit_group_5
#check EffectiveMackeyGleason.FineGrid.rows320to336
#print axioms EffectiveMackeyGleason.FineGrid.rows320to336
#check EffectiveMackeyGleason.FineGrid.rows336to352
#print axioms EffectiveMackeyGleason.FineGrid.rows336to352
#check EffectiveMackeyGleason.FineGrid.rows320to352
#print axioms EffectiveMackeyGleason.FineGrid.rows320to352
#check EffectiveMackeyGleason.FineGrid.rows352to368
#print axioms EffectiveMackeyGleason.FineGrid.rows352to368
#check EffectiveMackeyGleason.FineGrid.rows368to384
#print axioms EffectiveMackeyGleason.FineGrid.rows368to384

audit_group_5
#check EffectiveMackeyGleason.FineGrid.rows352to384
#print axioms EffectiveMackeyGleason.FineGrid.rows352to384
#check EffectiveMackeyGleason.FineGrid.rows320to384
#print axioms EffectiveMackeyGleason.FineGrid.rows320to384
#check EffectiveMackeyGleason.FineGrid.rows256to384
#print axioms EffectiveMackeyGleason.FineGrid.rows256to384
#check EffectiveMackeyGleason.FineGrid.rows384to400
#print axioms EffectiveMackeyGleason.FineGrid.rows384to400
#check EffectiveMackeyGleason.FineGrid.rows400to416
#print axioms EffectiveMackeyGleason.FineGrid.rows400to416

audit_group_5
#check EffectiveMackeyGleason.FineGrid.rows384to416
#print axioms EffectiveMackeyGleason.FineGrid.rows384to416
#check EffectiveMackeyGleason.FineGrid.rows416to432
#print axioms EffectiveMackeyGleason.FineGrid.rows416to432
#check EffectiveMackeyGleason.FineGrid.rows432to448
#print axioms EffectiveMackeyGleason.FineGrid.rows432to448
#check EffectiveMackeyGleason.FineGrid.rows416to448
#print axioms EffectiveMackeyGleason.FineGrid.rows416to448
#check EffectiveMackeyGleason.FineGrid.rows384to448
#print axioms EffectiveMackeyGleason.FineGrid.rows384to448

audit_group_5
#check EffectiveMackeyGleason.FineGrid.rows448to464
#print axioms EffectiveMackeyGleason.FineGrid.rows448to464
#check EffectiveMackeyGleason.FineGrid.rows464to480
#print axioms EffectiveMackeyGleason.FineGrid.rows464to480
#check EffectiveMackeyGleason.FineGrid.rows448to480
#print axioms EffectiveMackeyGleason.FineGrid.rows448to480
#check EffectiveMackeyGleason.FineGrid.rows480to496
#print axioms EffectiveMackeyGleason.FineGrid.rows480to496
#check EffectiveMackeyGleason.FineGrid.rows496to512
#print axioms EffectiveMackeyGleason.FineGrid.rows496to512

audit_group_5
#check EffectiveMackeyGleason.FineGrid.rows480to512
#print axioms EffectiveMackeyGleason.FineGrid.rows480to512
#check EffectiveMackeyGleason.FineGrid.rows448to512
#print axioms EffectiveMackeyGleason.FineGrid.rows448to512
#check EffectiveMackeyGleason.FineGrid.rows384to512
#print axioms EffectiveMackeyGleason.FineGrid.rows384to512
#check EffectiveMackeyGleason.FineGrid.rows256to512
#print axioms EffectiveMackeyGleason.FineGrid.rows256to512
#check EffectiveMackeyGleason.FineGrid.single
#print axioms EffectiveMackeyGleason.FineGrid.single

audit_group_5
#check EffectiveMackeyGleason.FineGrid.join
#print axioms EffectiveMackeyGleason.FineGrid.join
#check EffectiveMackeyGleason.FineGrid.rows512to528
#print axioms EffectiveMackeyGleason.FineGrid.rows512to528
#check EffectiveMackeyGleason.FineGrid.rows528to544
#print axioms EffectiveMackeyGleason.FineGrid.rows528to544
#check EffectiveMackeyGleason.FineGrid.rows512to544
#print axioms EffectiveMackeyGleason.FineGrid.rows512to544
#check EffectiveMackeyGleason.FineGrid.rows544to560
#print axioms EffectiveMackeyGleason.FineGrid.rows544to560

audit_group_5
#check EffectiveMackeyGleason.FineGrid.rows560to576
#print axioms EffectiveMackeyGleason.FineGrid.rows560to576
#check EffectiveMackeyGleason.FineGrid.rows544to576
#print axioms EffectiveMackeyGleason.FineGrid.rows544to576
#check EffectiveMackeyGleason.FineGrid.rows512to576
#print axioms EffectiveMackeyGleason.FineGrid.rows512to576
#check EffectiveMackeyGleason.FineGrid.rows576to592
#print axioms EffectiveMackeyGleason.FineGrid.rows576to592
#check EffectiveMackeyGleason.FineGrid.rows592to608
#print axioms EffectiveMackeyGleason.FineGrid.rows592to608

audit_group_5
#check EffectiveMackeyGleason.FineGrid.rows576to608
#print axioms EffectiveMackeyGleason.FineGrid.rows576to608
#check EffectiveMackeyGleason.FineGrid.rows608to624
#print axioms EffectiveMackeyGleason.FineGrid.rows608to624
#check EffectiveMackeyGleason.FineGrid.rows624to640
#print axioms EffectiveMackeyGleason.FineGrid.rows624to640
#check EffectiveMackeyGleason.FineGrid.rows608to640
#print axioms EffectiveMackeyGleason.FineGrid.rows608to640
#check EffectiveMackeyGleason.FineGrid.rows576to640
#print axioms EffectiveMackeyGleason.FineGrid.rows576to640

audit_group_5
#check EffectiveMackeyGleason.FineGrid.rows512to640
#print axioms EffectiveMackeyGleason.FineGrid.rows512to640
#check EffectiveMackeyGleason.FineGrid.rows640to656
#print axioms EffectiveMackeyGleason.FineGrid.rows640to656
#check EffectiveMackeyGleason.FineGrid.rows656to672
#print axioms EffectiveMackeyGleason.FineGrid.rows656to672
#check EffectiveMackeyGleason.FineGrid.rows640to672
#print axioms EffectiveMackeyGleason.FineGrid.rows640to672
#check EffectiveMackeyGleason.FineGrid.rows672to688
#print axioms EffectiveMackeyGleason.FineGrid.rows672to688

audit_group_5
#check EffectiveMackeyGleason.FineGrid.rows688to704
#print axioms EffectiveMackeyGleason.FineGrid.rows688to704
#check EffectiveMackeyGleason.FineGrid.rows672to704
#print axioms EffectiveMackeyGleason.FineGrid.rows672to704
#check EffectiveMackeyGleason.FineGrid.rows640to704
#print axioms EffectiveMackeyGleason.FineGrid.rows640to704
#check EffectiveMackeyGleason.FineGrid.rows704to720
#print axioms EffectiveMackeyGleason.FineGrid.rows704to720
#check EffectiveMackeyGleason.FineGrid.rows720to736
#print axioms EffectiveMackeyGleason.FineGrid.rows720to736

audit_group_5
#check EffectiveMackeyGleason.FineGrid.rows704to736
#print axioms EffectiveMackeyGleason.FineGrid.rows704to736
#check EffectiveMackeyGleason.FineGrid.rows736to752
#print axioms EffectiveMackeyGleason.FineGrid.rows736to752
#check EffectiveMackeyGleason.FineGrid.rows752to768
#print axioms EffectiveMackeyGleason.FineGrid.rows752to768
#check EffectiveMackeyGleason.FineGrid.rows736to768
#print axioms EffectiveMackeyGleason.FineGrid.rows736to768
#check EffectiveMackeyGleason.FineGrid.rows704to768
#print axioms EffectiveMackeyGleason.FineGrid.rows704to768

audit_group_5
#check EffectiveMackeyGleason.FineGrid.rows640to768
#print axioms EffectiveMackeyGleason.FineGrid.rows640to768
#check EffectiveMackeyGleason.FineGrid.rows512to768
#print axioms EffectiveMackeyGleason.FineGrid.rows512to768
#check EffectiveMackeyGleason.FineGrid.rows768to784
#print axioms EffectiveMackeyGleason.FineGrid.rows768to784
#check EffectiveMackeyGleason.FineGrid.rows784to800
#print axioms EffectiveMackeyGleason.FineGrid.rows784to800
#check EffectiveMackeyGleason.FineGrid.rows768to800
#print axioms EffectiveMackeyGleason.FineGrid.rows768to800

audit_group_5
#check EffectiveMackeyGleason.FineGrid.rows800to816
#print axioms EffectiveMackeyGleason.FineGrid.rows800to816
#check EffectiveMackeyGleason.FineGrid.rows816to832
#print axioms EffectiveMackeyGleason.FineGrid.rows816to832
#check EffectiveMackeyGleason.FineGrid.rows800to832
#print axioms EffectiveMackeyGleason.FineGrid.rows800to832
#check EffectiveMackeyGleason.FineGrid.rows768to832
#print axioms EffectiveMackeyGleason.FineGrid.rows768to832
#check EffectiveMackeyGleason.FineGrid.rows832to848
#print axioms EffectiveMackeyGleason.FineGrid.rows832to848

audit_group_5
#check EffectiveMackeyGleason.FineGrid.rows848to864
#print axioms EffectiveMackeyGleason.FineGrid.rows848to864
#check EffectiveMackeyGleason.FineGrid.rows832to864
#print axioms EffectiveMackeyGleason.FineGrid.rows832to864
#check EffectiveMackeyGleason.FineGrid.rows864to880
#print axioms EffectiveMackeyGleason.FineGrid.rows864to880
#check EffectiveMackeyGleason.FineGrid.rows880to896
#print axioms EffectiveMackeyGleason.FineGrid.rows880to896
#check EffectiveMackeyGleason.FineGrid.rows864to896
#print axioms EffectiveMackeyGleason.FineGrid.rows864to896

audit_group_5
#check EffectiveMackeyGleason.FineGrid.rows832to896
#print axioms EffectiveMackeyGleason.FineGrid.rows832to896
#check EffectiveMackeyGleason.FineGrid.rows768to896
#print axioms EffectiveMackeyGleason.FineGrid.rows768to896
#check EffectiveMackeyGleason.FineGrid.rows896to912
#print axioms EffectiveMackeyGleason.FineGrid.rows896to912
#check EffectiveMackeyGleason.FineGrid.rows912to928
#print axioms EffectiveMackeyGleason.FineGrid.rows912to928
#check EffectiveMackeyGleason.FineGrid.rows896to928
#print axioms EffectiveMackeyGleason.FineGrid.rows896to928

audit_group_5
#check EffectiveMackeyGleason.FineGrid.rows928to944
#print axioms EffectiveMackeyGleason.FineGrid.rows928to944
#check EffectiveMackeyGleason.FineGrid.rows944to960
#print axioms EffectiveMackeyGleason.FineGrid.rows944to960
#check EffectiveMackeyGleason.FineGrid.rows928to960
#print axioms EffectiveMackeyGleason.FineGrid.rows928to960
#check EffectiveMackeyGleason.FineGrid.rows896to960
#print axioms EffectiveMackeyGleason.FineGrid.rows896to960
#check EffectiveMackeyGleason.FineGrid.rows960to976
#print axioms EffectiveMackeyGleason.FineGrid.rows960to976

audit_group_5
#check EffectiveMackeyGleason.FineGrid.rows976to992
#print axioms EffectiveMackeyGleason.FineGrid.rows976to992
#check EffectiveMackeyGleason.FineGrid.rows960to992
#print axioms EffectiveMackeyGleason.FineGrid.rows960to992
#check EffectiveMackeyGleason.FineGrid.rows992to1008
#print axioms EffectiveMackeyGleason.FineGrid.rows992to1008
#check EffectiveMackeyGleason.FineGrid.rows1008to1024
#print axioms EffectiveMackeyGleason.FineGrid.rows1008to1024
#check EffectiveMackeyGleason.FineGrid.rows992to1024
#print axioms EffectiveMackeyGleason.FineGrid.rows992to1024

audit_group_5
#check EffectiveMackeyGleason.FineGrid.rows960to1024
#print axioms EffectiveMackeyGleason.FineGrid.rows960to1024
#check EffectiveMackeyGleason.FineGrid.rows896to1024
#print axioms EffectiveMackeyGleason.FineGrid.rows896to1024
#check EffectiveMackeyGleason.FineGrid.rows768to1024
#print axioms EffectiveMackeyGleason.FineGrid.rows768to1024
#check EffectiveMackeyGleason.FineGrid.Y_formula
#print axioms EffectiveMackeyGleason.FineGrid.Y_formula
#check EffectiveMackeyGleason.FineGrid.Y_zero
#print axioms EffectiveMackeyGleason.FineGrid.Y_zero

audit_group_5
#check EffectiveMackeyGleason.FineGrid.max_scale
#print axioms EffectiveMackeyGleason.FineGrid.max_scale
#check EffectiveMackeyGleason.FineGrid.T_formula
#print axioms EffectiveMackeyGleason.FineGrid.T_formula
#check EffectiveMackeyGleason.FineGrid.block_all
#print axioms EffectiveMackeyGleason.FineGrid.block_all
#check EffectiveMackeyGleason.FineGrid.read_height
#print axioms EffectiveMackeyGleason.FineGrid.read_height
#check EffectiveMackeyGleason.FineGrid.total_sum
#print axioms EffectiveMackeyGleason.FineGrid.total_sum

audit_group_5
#check EffectiveMackeyGleason.FineGrid.t_pos
#print axioms EffectiveMackeyGleason.FineGrid.t_pos
#check EffectiveMackeyGleason.FineGrid.T_pos
#print axioms EffectiveMackeyGleason.FineGrid.T_pos
#check EffectiveMackeyGleason.FineGrid.P_pos
#print axioms EffectiveMackeyGleason.FineGrid.P_pos
#check EffectiveMackeyGleason.FineGrid.T_eq
#print axioms EffectiveMackeyGleason.FineGrid.T_eq
#check EffectiveMackeyGleason.FineGrid.Y_eq
#print axioms EffectiveMackeyGleason.FineGrid.Y_eq

audit_group_5
#check EffectiveMackeyGleason.FineGrid.J_eq
#print axioms EffectiveMackeyGleason.FineGrid.J_eq
#check EffectiveMackeyGleason.FineGrid.J_sum
#print axioms EffectiveMackeyGleason.FineGrid.J_sum
#check EffectiveMackeyGleason.FineGrid.cleared
#print axioms EffectiveMackeyGleason.FineGrid.cleared
#check EffectiveMackeyGleason.FineGrid.combine
#print axioms EffectiveMackeyGleason.FineGrid.combine
#check EffectiveMackeyGleason.FineGrid.cost_eq
#print axioms EffectiveMackeyGleason.FineGrid.cost_eq

audit_group_5
#check EffectiveMackeyGleason.FineGrid.grid_gap
#print axioms EffectiveMackeyGleason.FineGrid.grid_gap
#check EffectiveMackeyGleason.FineGrid.peak_lower
#print axioms EffectiveMackeyGleason.FineGrid.peak_lower
#check EffectiveMackeyGleason.FineGrid.off_peak
#print axioms EffectiveMackeyGleason.FineGrid.off_peak
#check EffectiveMackeyGleason.FineGrid.unique_peak
#print axioms EffectiveMackeyGleason.FineGrid.unique_peak
#check EffectiveMackeyGleason.FineGrid.grid_bound_strict
#print axioms EffectiveMackeyGleason.FineGrid.grid_bound_strict

audit_group_5
#check EffectiveMackeyGleason.FineGrid.grid_bound
#print axioms EffectiveMackeyGleason.FineGrid.grid_bound
#check EffectiveMackeyGleason.FineMirror.cast_cost
#print axioms EffectiveMackeyGleason.FineMirror.cast_cost
#check EffectiveMackeyGleason.FineMirror.slope_le
#print axioms EffectiveMackeyGleason.FineMirror.slope_le
#check EffectiveMackeyGleason.FineMirror.root_bound
#print axioms EffectiveMackeyGleason.FineMirror.root_bound
#check EffectiveMackeyGleason.FineMirror.upper_le_Y
#print axioms EffectiveMackeyGleason.FineMirror.upper_le_Y

audit_group_5
#check EffectiveMackeyGleason.FineMirror.grid_cell
#print axioms EffectiveMackeyGleason.FineMirror.grid_cell
#check EffectiveMackeyGleason.FineMirror.grid_verified
#print axioms EffectiveMackeyGleason.FineMirror.grid_verified
#check EffectiveMackeyGleason.FineMirror.maximum_spec
#print axioms EffectiveMackeyGleason.FineMirror.maximum_spec
#check EffectiveMackeyGleason.FineMirror.maximum_mono
#print axioms EffectiveMackeyGleason.FineMirror.maximum_mono
#check EffectiveMackeyGleason.FineMirror.maximum_integral_cell
#print axioms EffectiveMackeyGleason.FineMirror.maximum_integral_cell

audit_group_5
#check EffectiveMackeyGleason.FineMirror.maximum_integral_verified
#print axioms EffectiveMackeyGleason.FineMirror.maximum_integral_verified
#check EffectiveMackeyGleason.FineMirror.spectral_contraction_verified
#print axioms EffectiveMackeyGleason.FineMirror.spectral_contraction_verified
#check EffectiveMackeyGleason.FineMirror.sampled_contraction_verified
#print axioms EffectiveMackeyGleason.FineMirror.sampled_contraction_verified
#check EffectiveMackeyGleason.FineMirror.spectral_contraction_exact
#print axioms EffectiveMackeyGleason.FineMirror.spectral_contraction_exact
#check EffectiveMackeyGleason.FineMirror.sampled_contraction_exact
#print axioms EffectiveMackeyGleason.FineMirror.sampled_contraction_exact

audit_group_5
#check EffectiveMackeyGleason.FineMirror.common_cut_verified
#print axioms EffectiveMackeyGleason.FineMirror.common_cut_verified
#check EffectiveMackeyGleason.FineMatrix.mass_pos
#print axioms EffectiveMackeyGleason.FineMatrix.mass_pos
#check EffectiveMackeyGleason.FineMatrix.mass_sum
#print axioms EffectiveMackeyGleason.FineMatrix.mass_sum
#check EffectiveMackeyGleason.FineMatrix.pinch_add
#print axioms EffectiveMackeyGleason.FineMatrix.pinch_add
#check EffectiveMackeyGleason.FineMatrix.pinch_star
#print axioms EffectiveMackeyGleason.FineMatrix.pinch_star

audit_group_5
#check EffectiveMackeyGleason.FineMatrix.average
#print axioms EffectiveMackeyGleason.FineMatrix.average
#check EffectiveMackeyGleason.FineMatrix.law
#print axioms EffectiveMackeyGleason.FineMatrix.law
#check EffectiveMackeyGleason.FineMatrix.expected_sample
#print axioms EffectiveMackeyGleason.FineMatrix.expected_sample
#check EffectiveMackeyGleason.FineMatrix.expected_potential
#print axioms EffectiveMackeyGleason.FineMatrix.expected_potential
#check EffectiveMackeyGleason.FineMatrix.select_trial
#print axioms EffectiveMackeyGleason.FineMatrix.select_trial

audit_group_5
#check EffectiveMackeyGleason.FineMatrix.common_sample
#print axioms EffectiveMackeyGleason.FineMatrix.common_sample
#check EffectiveMackeyGleason.FineMatrix.common_potential
#print axioms EffectiveMackeyGleason.FineMatrix.common_potential
#check EffectiveMackeyGleason.FineMatrix.cut_star
#print axioms EffectiveMackeyGleason.FineMatrix.cut_star
#check EffectiveMackeyGleason.FineMatrix.cut_idempotent
#print axioms EffectiveMackeyGleason.FineMatrix.cut_idempotent
#check EffectiveMackeyGleason.FineMatrix.diagonal_star
#print axioms EffectiveMackeyGleason.FineMatrix.diagonal_star

audit_group_5
#check EffectiveMackeyGleason.FineMatrix.diagonal_cut
#print axioms EffectiveMackeyGleason.FineMatrix.diagonal_cut
#check EffectiveMackeyGleason.FineMatrix.profile_cut
#print axioms EffectiveMackeyGleason.FineMatrix.profile_cut
#check EffectiveMackeyGleason.FineMatrix.common_cut
#print axioms EffectiveMackeyGleason.FineMatrix.common_cut
#check EffectiveMackeyGleason.FineMirror.envelope_continuous
#print axioms EffectiveMackeyGleason.FineMirror.envelope_continuous
#check EffectiveMackeyGleason.FineMirror.envelope_integral
#print axioms EffectiveMackeyGleason.FineMirror.envelope_integral

audit_group_5
#check EffectiveMackeyGleason.FineMirror.mesh_index
#print axioms EffectiveMackeyGleason.FineMirror.mesh_index
#check EffectiveMackeyGleason.FineMirror.F_le_upper
#print axioms EffectiveMackeyGleason.FineMirror.F_le_upper
#check EffectiveMackeyGleason.FineMirror.envelope_bound
#print axioms EffectiveMackeyGleason.FineMirror.envelope_bound
#check EffectiveMackeyGleason.FineMirror.grid_envelope
#print axioms EffectiveMackeyGleason.FineMirror.grid_envelope
#check EffectiveMackeyGleason.FineMirror.supporting_line
#print axioms EffectiveMackeyGleason.FineMirror.supporting_line

audit_group_5
#check EffectiveMackeyGleason.FineMirror.spectral_contraction
#print axioms EffectiveMackeyGleason.FineMirror.spectral_contraction
#check EffectiveMackeyGleason.FineMirror.sampled_contraction
#print axioms EffectiveMackeyGleason.FineMirror.sampled_contraction
#check EMG.FiniteCut.aggregate
#print axioms EMG.FiniteCut.aggregate
#check EMG.FiniteCut.same_basis
#print axioms EMG.FiniteCut.same_basis
#check EMG.FiniteCut.select
#print axioms EMG.FiniteCut.select

audit_group_5
#check EMG.FiveAxes.fixed_mean
#print axioms EMG.FiveAxes.fixed_mean
#check EMG.FiveAxes.pair
#print axioms EMG.FiveAxes.pair
#check EMG.FiveAxes.mix
#print axioms EMG.FiveAxes.mix
#check EMG.FiveAxes.change_axes
#print axioms EMG.FiveAxes.change_axes
#check EMG.FiveAxes.split_axes
#print axioms EMG.FiveAxes.split_axes

audit_group_5
#check EMG.FiveAxes.complement
#print axioms EMG.FiveAxes.complement
#check EMG.FiveAxes.frame
#print axioms EMG.FiveAxes.frame
#check EMG.FiveAxes.low
#print axioms EMG.FiveAxes.low
#check EMG.FiveAxes.high
#print axioms EMG.FiveAxes.high
#check EMG.FiveAxes.digit
#print axioms EMG.FiveAxes.digit

audit_group_5
#check EMG.FiveAxes.restore
#print axioms EMG.FiveAxes.restore
#check EMG.FiveAxes.orbit_bound
#print axioms EMG.FiveAxes.orbit_bound
#check EMG.FiveAxes.start
#print axioms EMG.FiveAxes.start
#check EMG.FiveAxes.score_bound
#print axioms EMG.FiveAxes.score_bound
#check EMG.FiveAxes.score_step
#print axioms EMG.FiveAxes.score_step

audit_group_5
#check EMG.FiveAxes.telescope
#print axioms EMG.FiveAxes.telescope
#check EMG.FiveAxes.reflection
#print axioms EMG.FiveAxes.reflection
#check EMG.FiveAxes.even
#print axioms EMG.FiveAxes.even
#check EMG.FiveAxes.layers
#print axioms EMG.FiveAxes.layers
#check EMG.FiveAxes.restrict
#print axioms EMG.FiveAxes.restrict

audit_group_5
#check EMG.FiveAxes.grid_difference
#print axioms EMG.FiveAxes.grid_difference
#check EMG.FiveAxes.mesh
#print axioms EMG.FiveAxes.mesh
#check EMG.Flat.character
#print axioms EMG.Flat.character
#check EMG.Flat.exists_flat
#print axioms EMG.Flat.exists_flat
#check EMG.Flat.energy
#print axioms EMG.Flat.energy

audit_group_5
#check EMG.Flat.residual
#print axioms EMG.Flat.residual
#check EMG.Flat.split_energy
#print axioms EMG.Flat.split_energy
#check EMG.Flat.invariant
#print axioms EMG.Flat.invariant
#check EMG.Flat.flatten
#print axioms EMG.Flat.flatten
#check EMG.Flat.two_bases
#print axioms EMG.Flat.two_bases

audit_group_5
#check EMG.Flat.centered_trace
#print axioms EMG.Flat.centered_trace
#check EMG.Flat.centered_energy
#print axioms EMG.Flat.centered_energy
#check EMG.Flat.off_center
#print axioms EMG.Flat.off_center
#check EMG.Flat.rotate_center
#print axioms EMG.Flat.rotate_center
#check EMG.Flat.capture
#print axioms EMG.Flat.capture

audit_group_5
#check EMG.Operator.cross_add
#print axioms EMG.Operator.cross_add
#check EMG.Operator.cross_smul
#print axioms EMG.Operator.cross_smul
#check EMG.Operator.reverse_zero
#print axioms EMG.Operator.reverse_zero
#check EMG.Operator.cut_compl
#print axioms EMG.Operator.cut_compl
#check EMG.Operator.cut_norm
#print axioms EMG.Operator.cut_norm

audit_group_5
#check EMG.Operator.norm_cut
#print axioms EMG.Operator.norm_cut
#check EMG.Operator.perpendicular_norm
#print axioms EMG.Operator.perpendicular_norm
#check EMG.Operator.cross_unit
#print axioms EMG.Operator.cross_unit
#check EMG.Operator.mirror_self
#print axioms EMG.Operator.mirror_self
#check EMG.Operator.mirror_sq
#print axioms EMG.Operator.mirror_sq

audit_group_5
#check EMG.Operator.turn_apply
#print axioms EMG.Operator.turn_apply
#check EMG.Operator.turn_twice
#print axioms EMG.Operator.turn_twice
#check EMG.Operator.turn_proj
#print axioms EMG.Operator.turn_proj
#check EMG.Operator.turn_neg
#print axioms EMG.Operator.turn_neg
#check EMG.Operator.turn_cross
#print axioms EMG.Operator.turn_cross

audit_group_5
#check EMG.Operator.arc_sq
#print axioms EMG.Operator.arc_sq
#check EMG.Operator.turn_arc
#print axioms EMG.Operator.turn_arc
#check EMG.Operator.mirror_fix
#print axioms EMG.Operator.mirror_fix
#check EMG.Operator.turn_fixed
#print axioms EMG.Operator.turn_fixed
#check EMG.Operator.turn_mirror
#print axioms EMG.Operator.turn_mirror

audit_group_5
#check EMG.Operator.arc_symmetry
#print axioms EMG.Operator.arc_symmetry
#check EMG.Operator.half_projection
#print axioms EMG.Operator.half_projection
#check EMG.Operator.cross_projection
#print axioms EMG.Operator.cross_projection
#check EMG.Operator.cross_zero
#print axioms EMG.Operator.cross_zero
#check EMG.Operator.mirror_cross_projection
#print axioms EMG.Operator.mirror_cross_projection

audit_group_5
#check EMG.Operator.cross_difference
#print axioms EMG.Operator.cross_difference
#check EMG.Operator.reflection_cost
#print axioms EMG.Operator.reflection_cost
#check EMG.Flow.edge_cancel
#print axioms EMG.Flow.edge_cancel
#check EMG.Flow.pack_root
#print axioms EMG.Flow.pack_root
#check EMG.Flow.pack_leaves
#print axioms EMG.Flow.pack_leaves

audit_group_5
#check EMG.Flow.rows_root
#print axioms EMG.Flow.rows_root
#check EMG.Flow.rows_leaves
#print axioms EMG.Flow.rows_leaves
#check EMG.Flow.rows_cost
#print axioms EMG.Flow.rows_cost
#check EMG.Flow.scaled_flow
#print axioms EMG.Flow.scaled_flow
#check EMG.Flow.split_ray
#print axioms EMG.Flow.split_ray

audit_group_5
#check EMG.Flow.split_list
#print axioms EMG.Flow.split_list
#check EMG.Flow.pad
#print axioms EMG.Flow.pad
#check EMG.Flow.loads
#print axioms EMG.Flow.loads
#check EMG.Flow.finite_routing
#print axioms EMG.Flow.finite_routing
#check EMG.Flow.ratio_threshold
#print axioms EMG.Flow.ratio_threshold

audit_group_5
#check EMG.Flow.mass_nonpos
#print axioms EMG.Flow.mass_nonpos
#check EMG.Flow.routing_of_family
#print axioms EMG.Flow.routing_of_family
#check EMG.Flow.routing
#print axioms EMG.Flow.routing
#check EMG.Flow.linear_constant_of_family
#print axioms EMG.Flow.linear_constant_of_family
#check EMG.Flow.signed_reverse
#print axioms EMG.Flow.signed_reverse

audit_group_5
#check EMG.Flow.signed_bound
#print axioms EMG.Flow.signed_bound
#check EMG.Flow.supports_of_edges
#print axioms EMG.Flow.supports_of_edges
#check EMG.Flow.routing_of_edges
#print axioms EMG.Flow.routing_of_edges
#check EMG.TracialCut.rev
#print axioms EMG.TracialCut.rev
#check EMG.TracialCut.diff
#print axioms EMG.TracialCut.diff

audit_group_5
#check EMG.TracialCut.small_cover
#print axioms EMG.TracialCut.small_cover
#check EMG.TracialCut.balanced_domination
#print axioms EMG.TracialCut.balanced_domination
#check EMG.InfiniteFit.copy_fit
#print axioms EMG.InfiniteFit.copy_fit
#check EMG.InfiniteFit.diagonal_fit
#print axioms EMG.InfiniteFit.diagonal_fit
#check EMG.InfiniteFit.finite_average
#print axioms EMG.InfiniteFit.finite_average

audit_group_5
#check EMG.InfiniteFit.direct_fit
#print axioms EMG.InfiniteFit.direct_fit
#check EMG.InfiniteFit.infinite
#print axioms EMG.InfiniteFit.infinite
#check EMG.InfiniteFit.odd_data
#print axioms EMG.InfiniteFit.odd_data
#check EMG.InfiniteFit.value_data
#print axioms EMG.InfiniteFit.value_data
#check EMG.InfiniteFit.window_values
#print axioms EMG.InfiniteFit.window_values

audit_group_5
#check EMG.InfiniteFit.window_fit
#print axioms EMG.InfiniteFit.window_fit
#check EMG.InfiniteFit.column_fit
#print axioms EMG.InfiniteFit.column_fit
#check EMG.InfiniteFit.two_columns
#print axioms EMG.InfiniteFit.two_columns
#check EMG.IntegralFlow.endpoint_assignment
#print axioms EMG.IntegralFlow.endpoint_assignment
#check EMG.IntegralFlow.incoming_sum
#print axioms EMG.IntegralFlow.incoming_sum

audit_group_5
#check EMG.IntegralFlow.incoming_add_capacity
#print axioms EMG.IntegralFlow.incoming_add_capacity
#check EMG.IntegralFlow.of_cuts
#print axioms EMG.IntegralFlow.of_cuts
#check EMG.Invariant.preserve
#print axioms EMG.Invariant.preserve
#check EMG.Invariant.fixed
#print axioms EMG.Invariant.fixed
#check EMG.Invariant.compose
#print axioms EMG.Invariant.compose

audit_group_5
#check EMG.Invariant.adjoint
#print axioms EMG.Invariant.adjoint
#check EMG.Invariant.inducing
#print axioms EMG.Invariant.inducing
#check EMG.Invariant.closed_range
#print axioms EMG.Invariant.closed_range
#check EMG.Invariant.eval_const
#print axioms EMG.Invariant.eval_const
#check EMG.Invariant.eval
#print axioms EMG.Invariant.eval

audit_group_5
#check EMG.Invariant.shift
#print axioms EMG.Invariant.shift
#check EMG.Invariant.transitive
#print axioms EMG.Invariant.transitive
#check EMG.Invariant.reverse_integral
#print axioms EMG.Invariant.reverse_integral
#check EMG.Invariant.right_integral
#print axioms EMG.Invariant.right_integral
#check EMG.Invariant.extension_integrable
#print axioms EMG.Invariant.extension_integrable

audit_group_5
#check EMG.Invariant.extension
#print axioms EMG.Invariant.extension
#check EMG.Invariant.integral_eq_of_int
#print axioms EMG.Invariant.integral_eq_of_int
#check EMG.Invariant.integral_eq
#print axioms EMG.Invariant.integral_eq
#check EMG.Invariant.const
#print axioms EMG.Invariant.const
#check EMG.Invariant.positive
#print axioms EMG.Invariant.positive

audit_group_5
#check EMG.Invariant.bounded
#print axioms EMG.Invariant.bounded
#check EMG.Invariant.orbit
#print axioms EMG.Invariant.orbit
#check EMG.Invariant.independent
#print axioms EMG.Invariant.independent
#check EMG.Invariant.invariant
#print axioms EMG.Invariant.invariant
#check EMG.Invariant.row
#print axioms EMG.Invariant.row

audit_group_5
#check EMG.Invariant.uniform
#print axioms EMG.Invariant.uniform
#check EMG.Invariant.normalize
#print axioms EMG.Invariant.normalize
#check EMG.Invariant.second
#print axioms EMG.Invariant.second
#check EMG.Invariant.diagonal_algebra
#print axioms EMG.Invariant.diagonal_algebra
#check EMG.Invariant.diagonal
#print axioms EMG.Invariant.diagonal

audit_group_5
#check EMG.Invariant.mixed
#print axioms EMG.Invariant.mixed
#check EMG.Invariant.fourth
#print axioms EMG.Invariant.fourth
#check EMG.Invariant.positive_orbit
#print axioms EMG.Invariant.positive_orbit
#check EMG.Invariant.radial_eq
#print axioms EMG.Invariant.radial_eq
#check EMG.Invariant.pole
#print axioms EMG.Invariant.pole

audit_group_5
#check EMG.Invariant.frame_sum
#print axioms EMG.Invariant.frame_sum
#check EMG.Invariant.triple
#print axioms EMG.Invariant.triple
#check EMG.Invariant.mean_bound
#print axioms EMG.Invariant.mean_bound
#check EMG.Invariant.test_orbit
#print axioms EMG.Invariant.test_orbit
#check EMG.Invariant.moments
#print axioms EMG.Invariant.moments

audit_group_5
#check EMG.Invariant.integration
#print axioms EMG.Invariant.integration
#check EMG.Invariant.realSlices
#print axioms EMG.Invariant.realSlices
#check EMG.Invariant.complete_frame
#print axioms EMG.Invariant.complete_frame
#check EMG.Invariant.complex_uniform
#print axioms EMG.Invariant.complex_uniform
#check EMG.Invariant.complex_second
#print axioms EMG.Invariant.complex_second

audit_group_5
#check EMG.Invariant.complex_mixed
#print axioms EMG.Invariant.complex_mixed
#check EMG.Invariant.complex_fourth
#print axioms EMG.Invariant.complex_fourth
#check EMG.Invariant.latitude_exists
#print axioms EMG.Invariant.latitude_exists
#check EMG.Invariant.profile_eq
#print axioms EMG.Invariant.profile_eq
#check EMG.Invariant.complex_pole
#print axioms EMG.Invariant.complex_pole

audit_group_5
#check EMG.Invariant.complex_triple
#print axioms EMG.Invariant.complex_triple
#check EMG.Invariant.complex_mean_bound
#print axioms EMG.Invariant.complex_mean_bound
#check EMG.Invariant.complex_test_orbit
#print axioms EMG.Invariant.complex_test_orbit
#check EMG.Invariant.complex_moments
#print axioms EMG.Invariant.complex_moments
#check EMG.Invariant.kernel_eq
#print axioms EMG.Invariant.kernel_eq

audit_group_5
#check EMG.Invariant.averages
#print axioms EMG.Invariant.averages
#check EMG.Invariant.scalarFit
#print axioms EMG.Invariant.scalarFit
#check EMG.Invariant.rayInputs
#print axioms EMG.Invariant.rayInputs
#check EMG.Invariant.axes
#print axioms EMG.Invariant.axes
#check EMG.Invariant.unitary
#print axioms EMG.Invariant.unitary

audit_group_5
#check EMG.Invariant.charts
#print axioms EMG.Invariant.charts
#check EMG.Invariant.unrestricted
#print axioms EMG.Invariant.unrestricted
#check EffectiveMackeyGleason.Joint.grid_step
#print axioms EffectiveMackeyGleason.Joint.grid_step
#check EffectiveMackeyGleason.Joint.potential_nonneg
#print axioms EffectiveMackeyGleason.Joint.potential_nonneg
#check EffectiveMackeyGleason.Joint.grid_reflect
#print axioms EffectiveMackeyGleason.Joint.grid_reflect

audit_group_5
#check EffectiveMackeyGleason.Joint.grid_mean_le
#print axioms EffectiveMackeyGleason.Joint.grid_mean_le
#check EffectiveMackeyGleason.Joint.splitChecked
#print axioms EffectiveMackeyGleason.Joint.splitChecked
#check EffectiveMackeyGleason.Joint.pointChecked
#print axioms EffectiveMackeyGleason.Joint.pointChecked
#check EffectiveMackeyGleason.Joint.seven_certificates
#print axioms EffectiveMackeyGleason.Joint.seven_certificates
#check EffectiveMackeyGleason.Joint.seven_peaks
#print axioms EffectiveMackeyGleason.Joint.seven_peaks

audit_group_5
#check EffectiveMackeyGleason.Joint.R7_exact
#print axioms EffectiveMackeyGleason.Joint.R7_exact
#check EffectiveMackeyGleason.Joint.R7_lt
#print axioms EffectiveMackeyGleason.Joint.R7_lt
#check EffectiveMackeyGleason.Joint.penalty_le
#print axioms EffectiveMackeyGleason.Joint.penalty_le
#check EffectiveMackeyGleason.Joint.charge_mix
#print axioms EffectiveMackeyGleason.Joint.charge_mix
#check EffectiveMackeyGleason.Joint.charge_scale
#print axioms EffectiveMackeyGleason.Joint.charge_scale

audit_group_5
#check EffectiveMackeyGleason.Joint.endpoint_integral
#print axioms EffectiveMackeyGleason.Joint.endpoint_integral
#check EffectiveMackeyGleason.Joint.continuous_cover
#print axioms EffectiveMackeyGleason.Joint.continuous_cover
#check EffectiveMackeyGleason.Joint.cover_bound
#print axioms EffectiveMackeyGleason.Joint.cover_bound
#check EffectiveMackeyGleason.Joint.Certified.cover_integral
#print axioms EffectiveMackeyGleason.Joint.Certified.cover_integral
#check EffectiveMackeyGleason.Joint.square_part_integral
#print axioms EffectiveMackeyGleason.Joint.square_part_integral

audit_group_5
#check EffectiveMackeyGleason.Joint.ceil_div_bound
#print axioms EffectiveMackeyGleason.Joint.ceil_div_bound
#check EffectiveMackeyGleason.Joint.cast_positive
#print axioms EffectiveMackeyGleason.Joint.cast_positive
#check EffectiveMackeyGleason.Joint.increment_bound
#print axioms EffectiveMackeyGleason.Joint.increment_bound
#check EffectiveMackeyGleason.Joint.closed_cell
#print axioms EffectiveMackeyGleason.Joint.closed_cell
#check EffectiveMackeyGleason.Joint.cell_partition
#print axioms EffectiveMackeyGleason.Joint.cell_partition

audit_group_5
#check EffectiveMackeyGleason.Joint.initial_real
#print axioms EffectiveMackeyGleason.Joint.initial_real
#check EffectiveMackeyGleason.Joint.initial_allowance
#print axioms EffectiveMackeyGleason.Joint.initial_allowance
#check EffectiveMackeyGleason.Joint.Certified.reflect
#print axioms EffectiveMackeyGleason.Joint.Certified.reflect
#check EffectiveMackeyGleason.Joint.Certified.maximum
#print axioms EffectiveMackeyGleason.Joint.Certified.maximum
#check EffectiveMackeyGleason.Joint.final_allowance
#print axioms EffectiveMackeyGleason.Joint.final_allowance

audit_group_5
#check EffectiveMackeyGleason.Joint.Certified.compressed
#print axioms EffectiveMackeyGleason.Joint.Certified.compressed
#check EffectiveMackeyGleason.Joint.objective_continuous
#print axioms EffectiveMackeyGleason.Joint.objective_continuous
#check EffectiveMackeyGleason.Joint.maximum_attained
#print axioms EffectiveMackeyGleason.Joint.maximum_attained
#check EffectiveMackeyGleason.Joint.le_maximum
#print axioms EffectiveMackeyGleason.Joint.le_maximum
#check EffectiveMackeyGleason.Joint.maximum_gap
#print axioms EffectiveMackeyGleason.Joint.maximum_gap

audit_group_5
#check EffectiveMackeyGleason.Joint.maximum_continuous
#print axioms EffectiveMackeyGleason.Joint.maximum_continuous
#check EffectiveMackeyGleason.Joint.Certified.integral_le
#print axioms EffectiveMackeyGleason.Joint.Certified.integral_le
#check EffectiveMackeyGleason.Joint.accumulate_zero
#print axioms EffectiveMackeyGleason.Joint.accumulate_zero
#check EffectiveMackeyGleason.Joint.initial_grid
#print axioms EffectiveMackeyGleason.Joint.initial_grid
#check EffectiveMackeyGleason.Joint.larger_eq
#print axioms EffectiveMackeyGleason.Joint.larger_eq

audit_group_5
#check EffectiveMackeyGleason.Joint.distance_zero
#print axioms EffectiveMackeyGleason.Joint.distance_zero
#check EffectiveMackeyGleason.Joint.Certified.row
#print axioms EffectiveMackeyGleason.Joint.Certified.row
#check EffectiveMackeyGleason.Joint.Certified.common
#print axioms EffectiveMackeyGleason.Joint.Certified.common
#check EffectiveMackeyGleason.Joint.Certified.symmetric
#print axioms EffectiveMackeyGleason.Joint.Certified.symmetric
#check EffectiveMackeyGleason.Joint.Certified.peak
#print axioms EffectiveMackeyGleason.Joint.Certified.peak

audit_group_5
#check EffectiveMackeyGleason.Joint.Certified.left
#print axioms EffectiveMackeyGleason.Joint.Certified.left
#check EffectiveMackeyGleason.Joint.Certified.even
#print axioms EffectiveMackeyGleason.Joint.Certified.even
#check EffectiveMackeyGleason.Joint.Certified.chord
#print axioms EffectiveMackeyGleason.Joint.Certified.chord
#check EffectiveMackeyGleason.Joint.paired_integral
#print axioms EffectiveMackeyGleason.Joint.paired_integral
#check EffectiveMackeyGleason.Joint.Certified.mean_le
#print axioms EffectiveMackeyGleason.Joint.Certified.mean_le

audit_group_5
#check EffectiveMackeyGleason.Joint.Certified.paired_mean_le
#print axioms EffectiveMackeyGleason.Joint.Certified.paired_mean_le
#check EffectiveMackeyGleason.Joint.tail_integrable
#print axioms EffectiveMackeyGleason.Joint.tail_integrable
#check EffectiveMackeyGleason.Joint.reflected_pair
#print axioms EffectiveMackeyGleason.Joint.reflected_pair
#check EffectiveMackeyGleason.Joint.tail_compare
#print axioms EffectiveMackeyGleason.Joint.tail_compare
#check EffectiveMackeyGleason.Joint.value_range
#print axioms EffectiveMackeyGleason.Joint.value_range

audit_group_5
#check EffectiveMackeyGleason.Joint.value_gap
#print axioms EffectiveMackeyGleason.Joint.value_gap
#check EffectiveMackeyGleason.Joint.cell_gap
#print axioms EffectiveMackeyGleason.Joint.cell_gap
#check EffectiveMackeyGleason.Joint.interp_integer
#print axioms EffectiveMackeyGleason.Joint.interp_integer
#check EffectiveMackeyGleason.Joint.interp_gap
#print axioms EffectiveMackeyGleason.Joint.interp_gap
#check EffectiveMackeyGleason.Joint.potential_gap
#print axioms EffectiveMackeyGleason.Joint.potential_gap

audit_group_5
#check EffectiveMackeyGleason.Joint.potential_continuous
#print axioms EffectiveMackeyGleason.Joint.potential_continuous
#check EffectiveMackeyGleason.Joint.line_bound
#print axioms EffectiveMackeyGleason.Joint.line_bound
#check EffectiveMackeyGleason.Joint.vertex
#print axioms EffectiveMackeyGleason.Joint.vertex
#check EffectiveMackeyGleason.Joint.continuous_roof
#print axioms EffectiveMackeyGleason.Joint.continuous_roof
#check EffectiveMackeyGleason.Joint.accumulate_sum
#print axioms EffectiveMackeyGleason.Joint.accumulate_sum

audit_group_5
#check EffectiveMackeyGleason.Joint.roof_integral
#print axioms EffectiveMackeyGleason.Joint.roof_integral
#check EffectiveMackeyGleason.Joint.exact_of_deficit
#print axioms EffectiveMackeyGleason.Joint.exact_of_deficit
#check EffectiveMackeyGleason.Joint.rounding1
#print axioms EffectiveMackeyGleason.Joint.rounding1
#check EffectiveMackeyGleason.Joint.rounding2
#print axioms EffectiveMackeyGleason.Joint.rounding2
#check EffectiveMackeyGleason.Joint.rounding3
#print axioms EffectiveMackeyGleason.Joint.rounding3

audit_group_5
#check EffectiveMackeyGleason.Joint.rounding4
#print axioms EffectiveMackeyGleason.Joint.rounding4
#check EffectiveMackeyGleason.Joint.rounding5
#print axioms EffectiveMackeyGleason.Joint.rounding5
#check EffectiveMackeyGleason.Joint.rounding6
#print axioms EffectiveMackeyGleason.Joint.rounding6
#check EffectiveMackeyGleason.Joint.rounding7
#print axioms EffectiveMackeyGleason.Joint.rounding7
#check EffectiveMackeyGleason.Joint.rows1_0
#print axioms EffectiveMackeyGleason.Joint.rows1_0

audit_group_5
#check EffectiveMackeyGleason.Joint.rows1_16
#print axioms EffectiveMackeyGleason.Joint.rows1_16
#check EffectiveMackeyGleason.Joint.rows1_32
#print axioms EffectiveMackeyGleason.Joint.rows1_32
#check EffectiveMackeyGleason.Joint.rows1_48
#print axioms EffectiveMackeyGleason.Joint.rows1_48
#check EffectiveMackeyGleason.Joint.rows1_64
#print axioms EffectiveMackeyGleason.Joint.rows1_64
#check EffectiveMackeyGleason.Joint.rows1_80
#print axioms EffectiveMackeyGleason.Joint.rows1_80

audit_group_5
#check EffectiveMackeyGleason.Joint.rows1_96
#print axioms EffectiveMackeyGleason.Joint.rows1_96
#check EffectiveMackeyGleason.Joint.rows1_112
#print axioms EffectiveMackeyGleason.Joint.rows1_112
#check EffectiveMackeyGleason.Joint.rows1_128
#print axioms EffectiveMackeyGleason.Joint.rows1_128
#check EffectiveMackeyGleason.Joint.rows1_144
#print axioms EffectiveMackeyGleason.Joint.rows1_144
#check EffectiveMackeyGleason.Joint.rows1_160
#print axioms EffectiveMackeyGleason.Joint.rows1_160

audit_group_5
#check EffectiveMackeyGleason.Joint.rows1_176
#print axioms EffectiveMackeyGleason.Joint.rows1_176
#check EffectiveMackeyGleason.Joint.rows1_192
#print axioms EffectiveMackeyGleason.Joint.rows1_192
#check EffectiveMackeyGleason.Joint.rows1_208
#print axioms EffectiveMackeyGleason.Joint.rows1_208
#check EffectiveMackeyGleason.Joint.rows1_224
#print axioms EffectiveMackeyGleason.Joint.rows1_224
#check EffectiveMackeyGleason.Joint.rows1_240
#print axioms EffectiveMackeyGleason.Joint.rows1_240

audit_group_5
#check EffectiveMackeyGleason.Joint.rows1_256
#print axioms EffectiveMackeyGleason.Joint.rows1_256
#check EffectiveMackeyGleason.Joint.rows1_272
#print axioms EffectiveMackeyGleason.Joint.rows1_272
#check EffectiveMackeyGleason.Joint.rows1_288
#print axioms EffectiveMackeyGleason.Joint.rows1_288
#check EffectiveMackeyGleason.Joint.rows1_304
#print axioms EffectiveMackeyGleason.Joint.rows1_304
#check EffectiveMackeyGleason.Joint.rows1_320
#print axioms EffectiveMackeyGleason.Joint.rows1_320

audit_group_5
#check EffectiveMackeyGleason.Joint.rows1_336
#print axioms EffectiveMackeyGleason.Joint.rows1_336
#check EffectiveMackeyGleason.Joint.rows1_352
#print axioms EffectiveMackeyGleason.Joint.rows1_352
#check EffectiveMackeyGleason.Joint.rows1_368
#print axioms EffectiveMackeyGleason.Joint.rows1_368
#check EffectiveMackeyGleason.Joint.rows1_384
#print axioms EffectiveMackeyGleason.Joint.rows1_384
#check EffectiveMackeyGleason.Joint.rows1_400
#print axioms EffectiveMackeyGleason.Joint.rows1_400

audit_group_5
#check EffectiveMackeyGleason.Joint.rows1_416
#print axioms EffectiveMackeyGleason.Joint.rows1_416
#check EffectiveMackeyGleason.Joint.rows1_432
#print axioms EffectiveMackeyGleason.Joint.rows1_432
#check EffectiveMackeyGleason.Joint.rows1_448
#print axioms EffectiveMackeyGleason.Joint.rows1_448
#check EffectiveMackeyGleason.Joint.rows1_464
#print axioms EffectiveMackeyGleason.Joint.rows1_464
#check EffectiveMackeyGleason.Joint.rows1_480
#print axioms EffectiveMackeyGleason.Joint.rows1_480

audit_group_5
#check EffectiveMackeyGleason.Joint.rows1_496
#print axioms EffectiveMackeyGleason.Joint.rows1_496
#check EffectiveMackeyGleason.Joint.stage1
#print axioms EffectiveMackeyGleason.Joint.stage1
#check EffectiveMackeyGleason.Joint.rows2_0
#print axioms EffectiveMackeyGleason.Joint.rows2_0
#check EffectiveMackeyGleason.Joint.rows2_16
#print axioms EffectiveMackeyGleason.Joint.rows2_16
#check EffectiveMackeyGleason.Joint.rows2_32
#print axioms EffectiveMackeyGleason.Joint.rows2_32

audit_group_5
#check EffectiveMackeyGleason.Joint.rows2_48
#print axioms EffectiveMackeyGleason.Joint.rows2_48
#check EffectiveMackeyGleason.Joint.rows2_64
#print axioms EffectiveMackeyGleason.Joint.rows2_64
#check EffectiveMackeyGleason.Joint.rows2_80
#print axioms EffectiveMackeyGleason.Joint.rows2_80
#check EffectiveMackeyGleason.Joint.rows2_96
#print axioms EffectiveMackeyGleason.Joint.rows2_96
#check EffectiveMackeyGleason.Joint.rows2_112
#print axioms EffectiveMackeyGleason.Joint.rows2_112

audit_group_5
#check EffectiveMackeyGleason.Joint.rows2_128
#print axioms EffectiveMackeyGleason.Joint.rows2_128
#check EffectiveMackeyGleason.Joint.rows2_144
#print axioms EffectiveMackeyGleason.Joint.rows2_144
#check EffectiveMackeyGleason.Joint.rows2_160
#print axioms EffectiveMackeyGleason.Joint.rows2_160
#check EffectiveMackeyGleason.Joint.rows2_176
#print axioms EffectiveMackeyGleason.Joint.rows2_176
#check EffectiveMackeyGleason.Joint.rows2_192
#print axioms EffectiveMackeyGleason.Joint.rows2_192

audit_group_5
#check EffectiveMackeyGleason.Joint.rows2_208
#print axioms EffectiveMackeyGleason.Joint.rows2_208
#check EffectiveMackeyGleason.Joint.rows2_224
#print axioms EffectiveMackeyGleason.Joint.rows2_224
#check EffectiveMackeyGleason.Joint.rows2_240
#print axioms EffectiveMackeyGleason.Joint.rows2_240
#check EffectiveMackeyGleason.Joint.rows2_256
#print axioms EffectiveMackeyGleason.Joint.rows2_256
#check EffectiveMackeyGleason.Joint.rows2_272
#print axioms EffectiveMackeyGleason.Joint.rows2_272

audit_group_5
#check EffectiveMackeyGleason.Joint.rows2_288
#print axioms EffectiveMackeyGleason.Joint.rows2_288
#check EffectiveMackeyGleason.Joint.rows2_304
#print axioms EffectiveMackeyGleason.Joint.rows2_304
#check EffectiveMackeyGleason.Joint.rows2_320
#print axioms EffectiveMackeyGleason.Joint.rows2_320
#check EffectiveMackeyGleason.Joint.rows2_336
#print axioms EffectiveMackeyGleason.Joint.rows2_336
#check EffectiveMackeyGleason.Joint.rows2_352
#print axioms EffectiveMackeyGleason.Joint.rows2_352

audit_group_5
#check EffectiveMackeyGleason.Joint.rows2_368
#print axioms EffectiveMackeyGleason.Joint.rows2_368
#check EffectiveMackeyGleason.Joint.rows2_384
#print axioms EffectiveMackeyGleason.Joint.rows2_384
#check EffectiveMackeyGleason.Joint.rows2_400
#print axioms EffectiveMackeyGleason.Joint.rows2_400
#check EffectiveMackeyGleason.Joint.rows2_416
#print axioms EffectiveMackeyGleason.Joint.rows2_416
#check EffectiveMackeyGleason.Joint.rows2_432
#print axioms EffectiveMackeyGleason.Joint.rows2_432

audit_group_5
#check EffectiveMackeyGleason.Joint.rows2_448
#print axioms EffectiveMackeyGleason.Joint.rows2_448
#check EffectiveMackeyGleason.Joint.rows2_464
#print axioms EffectiveMackeyGleason.Joint.rows2_464
#check EffectiveMackeyGleason.Joint.rows2_480
#print axioms EffectiveMackeyGleason.Joint.rows2_480
#check EffectiveMackeyGleason.Joint.rows2_496
#print axioms EffectiveMackeyGleason.Joint.rows2_496
#check EffectiveMackeyGleason.Joint.stage2
#print axioms EffectiveMackeyGleason.Joint.stage2

audit_group_5
#check EffectiveMackeyGleason.Joint.rows3_0
#print axioms EffectiveMackeyGleason.Joint.rows3_0
#check EffectiveMackeyGleason.Joint.rows3_16
#print axioms EffectiveMackeyGleason.Joint.rows3_16
#check EffectiveMackeyGleason.Joint.rows3_32
#print axioms EffectiveMackeyGleason.Joint.rows3_32
#check EffectiveMackeyGleason.Joint.rows3_48
#print axioms EffectiveMackeyGleason.Joint.rows3_48
#check EffectiveMackeyGleason.Joint.rows3_64
#print axioms EffectiveMackeyGleason.Joint.rows3_64

audit_group_5
#check EffectiveMackeyGleason.Joint.rows3_80
#print axioms EffectiveMackeyGleason.Joint.rows3_80
#check EffectiveMackeyGleason.Joint.rows3_96
#print axioms EffectiveMackeyGleason.Joint.rows3_96
#check EffectiveMackeyGleason.Joint.rows3_112
#print axioms EffectiveMackeyGleason.Joint.rows3_112
#check EffectiveMackeyGleason.Joint.rows3_128
#print axioms EffectiveMackeyGleason.Joint.rows3_128
#check EffectiveMackeyGleason.Joint.rows3_144
#print axioms EffectiveMackeyGleason.Joint.rows3_144

audit_group_5
#check EffectiveMackeyGleason.Joint.rows3_160
#print axioms EffectiveMackeyGleason.Joint.rows3_160
#check EffectiveMackeyGleason.Joint.rows3_176
#print axioms EffectiveMackeyGleason.Joint.rows3_176
#check EffectiveMackeyGleason.Joint.rows3_192
#print axioms EffectiveMackeyGleason.Joint.rows3_192
#check EffectiveMackeyGleason.Joint.rows3_208
#print axioms EffectiveMackeyGleason.Joint.rows3_208
#check EffectiveMackeyGleason.Joint.rows3_224
#print axioms EffectiveMackeyGleason.Joint.rows3_224

audit_group_5
#check EffectiveMackeyGleason.Joint.rows3_240
#print axioms EffectiveMackeyGleason.Joint.rows3_240
#check EffectiveMackeyGleason.Joint.rows3_256
#print axioms EffectiveMackeyGleason.Joint.rows3_256
#check EffectiveMackeyGleason.Joint.rows3_272
#print axioms EffectiveMackeyGleason.Joint.rows3_272
#check EffectiveMackeyGleason.Joint.rows3_288
#print axioms EffectiveMackeyGleason.Joint.rows3_288
#check EffectiveMackeyGleason.Joint.rows3_304
#print axioms EffectiveMackeyGleason.Joint.rows3_304

audit_group_5
#check EffectiveMackeyGleason.Joint.rows3_320
#print axioms EffectiveMackeyGleason.Joint.rows3_320
#check EffectiveMackeyGleason.Joint.rows3_336
#print axioms EffectiveMackeyGleason.Joint.rows3_336
#check EffectiveMackeyGleason.Joint.rows3_352
#print axioms EffectiveMackeyGleason.Joint.rows3_352
#check EffectiveMackeyGleason.Joint.rows3_368
#print axioms EffectiveMackeyGleason.Joint.rows3_368
#check EffectiveMackeyGleason.Joint.rows3_384
#print axioms EffectiveMackeyGleason.Joint.rows3_384

audit_group_5
#check EffectiveMackeyGleason.Joint.rows3_400
#print axioms EffectiveMackeyGleason.Joint.rows3_400
#check EffectiveMackeyGleason.Joint.rows3_416
#print axioms EffectiveMackeyGleason.Joint.rows3_416
#check EffectiveMackeyGleason.Joint.rows3_432
#print axioms EffectiveMackeyGleason.Joint.rows3_432
#check EffectiveMackeyGleason.Joint.rows3_448
#print axioms EffectiveMackeyGleason.Joint.rows3_448
#check EffectiveMackeyGleason.Joint.rows3_464
#print axioms EffectiveMackeyGleason.Joint.rows3_464

audit_group_5
#check EffectiveMackeyGleason.Joint.rows3_480
#print axioms EffectiveMackeyGleason.Joint.rows3_480
#check EffectiveMackeyGleason.Joint.rows3_496
#print axioms EffectiveMackeyGleason.Joint.rows3_496
#check EffectiveMackeyGleason.Joint.stage3
#print axioms EffectiveMackeyGleason.Joint.stage3
#check EffectiveMackeyGleason.Joint.rows4_0
#print axioms EffectiveMackeyGleason.Joint.rows4_0
#check EffectiveMackeyGleason.Joint.rows4_16
#print axioms EffectiveMackeyGleason.Joint.rows4_16

audit_group_5
#check EffectiveMackeyGleason.Joint.rows4_32
#print axioms EffectiveMackeyGleason.Joint.rows4_32
#check EffectiveMackeyGleason.Joint.rows4_48
#print axioms EffectiveMackeyGleason.Joint.rows4_48
#check EffectiveMackeyGleason.Joint.rows4_64
#print axioms EffectiveMackeyGleason.Joint.rows4_64
#check EffectiveMackeyGleason.Joint.rows4_80
#print axioms EffectiveMackeyGleason.Joint.rows4_80
#check EffectiveMackeyGleason.Joint.rows4_96
#print axioms EffectiveMackeyGleason.Joint.rows4_96

audit_group_5
#check EffectiveMackeyGleason.Joint.rows4_112
#print axioms EffectiveMackeyGleason.Joint.rows4_112
#check EffectiveMackeyGleason.Joint.rows4_128
#print axioms EffectiveMackeyGleason.Joint.rows4_128
#check EffectiveMackeyGleason.Joint.rows4_144
#print axioms EffectiveMackeyGleason.Joint.rows4_144
#check EffectiveMackeyGleason.Joint.rows4_160
#print axioms EffectiveMackeyGleason.Joint.rows4_160
#check EffectiveMackeyGleason.Joint.rows4_176
#print axioms EffectiveMackeyGleason.Joint.rows4_176

audit_group_5
#check EffectiveMackeyGleason.Joint.rows4_192
#print axioms EffectiveMackeyGleason.Joint.rows4_192
#check EffectiveMackeyGleason.Joint.rows4_208
#print axioms EffectiveMackeyGleason.Joint.rows4_208
#check EffectiveMackeyGleason.Joint.rows4_224
#print axioms EffectiveMackeyGleason.Joint.rows4_224
#check EffectiveMackeyGleason.Joint.rows4_240
#print axioms EffectiveMackeyGleason.Joint.rows4_240
#check EffectiveMackeyGleason.Joint.rows4_256
#print axioms EffectiveMackeyGleason.Joint.rows4_256

audit_group_5
#check EffectiveMackeyGleason.Joint.rows4_272
#print axioms EffectiveMackeyGleason.Joint.rows4_272
#check EffectiveMackeyGleason.Joint.rows4_288
#print axioms EffectiveMackeyGleason.Joint.rows4_288
#check EffectiveMackeyGleason.Joint.rows4_304
#print axioms EffectiveMackeyGleason.Joint.rows4_304
#check EffectiveMackeyGleason.Joint.rows4_320
#print axioms EffectiveMackeyGleason.Joint.rows4_320
#check EffectiveMackeyGleason.Joint.rows4_336
#print axioms EffectiveMackeyGleason.Joint.rows4_336

audit_group_5
#check EffectiveMackeyGleason.Joint.rows4_352
#print axioms EffectiveMackeyGleason.Joint.rows4_352
#check EffectiveMackeyGleason.Joint.rows4_368
#print axioms EffectiveMackeyGleason.Joint.rows4_368
#check EffectiveMackeyGleason.Joint.rows4_384
#print axioms EffectiveMackeyGleason.Joint.rows4_384
#check EffectiveMackeyGleason.Joint.rows4_400
#print axioms EffectiveMackeyGleason.Joint.rows4_400
#check EffectiveMackeyGleason.Joint.rows4_416
#print axioms EffectiveMackeyGleason.Joint.rows4_416

audit_group_5
#check EffectiveMackeyGleason.Joint.rows4_432
#print axioms EffectiveMackeyGleason.Joint.rows4_432
#check EffectiveMackeyGleason.Joint.rows4_448
#print axioms EffectiveMackeyGleason.Joint.rows4_448
#check EffectiveMackeyGleason.Joint.rows4_464
#print axioms EffectiveMackeyGleason.Joint.rows4_464
#check EffectiveMackeyGleason.Joint.rows4_480
#print axioms EffectiveMackeyGleason.Joint.rows4_480
#check EffectiveMackeyGleason.Joint.rows4_496
#print axioms EffectiveMackeyGleason.Joint.rows4_496

audit_group_5
#check EffectiveMackeyGleason.Joint.stage4
#print axioms EffectiveMackeyGleason.Joint.stage4
#check EffectiveMackeyGleason.Joint.rows5_0
#print axioms EffectiveMackeyGleason.Joint.rows5_0
#check EffectiveMackeyGleason.Joint.rows5_16
#print axioms EffectiveMackeyGleason.Joint.rows5_16
#check EffectiveMackeyGleason.Joint.rows5_32
#print axioms EffectiveMackeyGleason.Joint.rows5_32
#check EffectiveMackeyGleason.Joint.rows5_48
#print axioms EffectiveMackeyGleason.Joint.rows5_48

audit_group_5
#check EffectiveMackeyGleason.Joint.rows5_64
#print axioms EffectiveMackeyGleason.Joint.rows5_64
#check EffectiveMackeyGleason.Joint.rows5_80
#print axioms EffectiveMackeyGleason.Joint.rows5_80
#check EffectiveMackeyGleason.Joint.rows5_96
#print axioms EffectiveMackeyGleason.Joint.rows5_96
#check EffectiveMackeyGleason.Joint.rows5_112
#print axioms EffectiveMackeyGleason.Joint.rows5_112
#check EffectiveMackeyGleason.Joint.rows5_128
#print axioms EffectiveMackeyGleason.Joint.rows5_128

audit_group_5
#check EffectiveMackeyGleason.Joint.rows5_144
#print axioms EffectiveMackeyGleason.Joint.rows5_144
#check EffectiveMackeyGleason.Joint.rows5_160
#print axioms EffectiveMackeyGleason.Joint.rows5_160
#check EffectiveMackeyGleason.Joint.rows5_176
#print axioms EffectiveMackeyGleason.Joint.rows5_176
#check EffectiveMackeyGleason.Joint.rows5_192
#print axioms EffectiveMackeyGleason.Joint.rows5_192
#check EffectiveMackeyGleason.Joint.rows5_208
#print axioms EffectiveMackeyGleason.Joint.rows5_208

audit_group_5
#check EffectiveMackeyGleason.Joint.rows5_224
#print axioms EffectiveMackeyGleason.Joint.rows5_224
#check EffectiveMackeyGleason.Joint.rows5_240
#print axioms EffectiveMackeyGleason.Joint.rows5_240
#check EffectiveMackeyGleason.Joint.rows5_256
#print axioms EffectiveMackeyGleason.Joint.rows5_256
#check EffectiveMackeyGleason.Joint.rows5_272
#print axioms EffectiveMackeyGleason.Joint.rows5_272
#check EffectiveMackeyGleason.Joint.rows5_288
#print axioms EffectiveMackeyGleason.Joint.rows5_288

audit_group_5
#check EffectiveMackeyGleason.Joint.rows5_304
#print axioms EffectiveMackeyGleason.Joint.rows5_304
#check EffectiveMackeyGleason.Joint.rows5_320
#print axioms EffectiveMackeyGleason.Joint.rows5_320
#check EffectiveMackeyGleason.Joint.rows5_336
#print axioms EffectiveMackeyGleason.Joint.rows5_336
#check EffectiveMackeyGleason.Joint.rows5_352
#print axioms EffectiveMackeyGleason.Joint.rows5_352
#check EffectiveMackeyGleason.Joint.rows5_368
#print axioms EffectiveMackeyGleason.Joint.rows5_368

audit_group_5
#check EffectiveMackeyGleason.Joint.rows5_384
#print axioms EffectiveMackeyGleason.Joint.rows5_384
#check EffectiveMackeyGleason.Joint.rows5_400
#print axioms EffectiveMackeyGleason.Joint.rows5_400
#check EffectiveMackeyGleason.Joint.rows5_416
#print axioms EffectiveMackeyGleason.Joint.rows5_416
#check EffectiveMackeyGleason.Joint.rows5_432
#print axioms EffectiveMackeyGleason.Joint.rows5_432
#check EffectiveMackeyGleason.Joint.rows5_448
#print axioms EffectiveMackeyGleason.Joint.rows5_448

audit_group_5
#check EffectiveMackeyGleason.Joint.rows5_464
#print axioms EffectiveMackeyGleason.Joint.rows5_464
#check EffectiveMackeyGleason.Joint.rows5_480
#print axioms EffectiveMackeyGleason.Joint.rows5_480
#check EffectiveMackeyGleason.Joint.rows5_496
#print axioms EffectiveMackeyGleason.Joint.rows5_496
#check EffectiveMackeyGleason.Joint.stage5
#print axioms EffectiveMackeyGleason.Joint.stage5
#check EffectiveMackeyGleason.Joint.rows6_0
#print axioms EffectiveMackeyGleason.Joint.rows6_0

audit_group_5
#check EffectiveMackeyGleason.Joint.rows6_16
#print axioms EffectiveMackeyGleason.Joint.rows6_16
#check EffectiveMackeyGleason.Joint.rows6_32
#print axioms EffectiveMackeyGleason.Joint.rows6_32
#check EffectiveMackeyGleason.Joint.rows6_48
#print axioms EffectiveMackeyGleason.Joint.rows6_48
#check EffectiveMackeyGleason.Joint.rows6_64
#print axioms EffectiveMackeyGleason.Joint.rows6_64
#check EffectiveMackeyGleason.Joint.rows6_80
#print axioms EffectiveMackeyGleason.Joint.rows6_80

audit_group_5
#check EffectiveMackeyGleason.Joint.rows6_96
#print axioms EffectiveMackeyGleason.Joint.rows6_96
#check EffectiveMackeyGleason.Joint.rows6_112
#print axioms EffectiveMackeyGleason.Joint.rows6_112
#check EffectiveMackeyGleason.Joint.rows6_128
#print axioms EffectiveMackeyGleason.Joint.rows6_128
#check EffectiveMackeyGleason.Joint.rows6_144
#print axioms EffectiveMackeyGleason.Joint.rows6_144
#check EffectiveMackeyGleason.Joint.rows6_160
#print axioms EffectiveMackeyGleason.Joint.rows6_160

audit_group_5
#check EffectiveMackeyGleason.Joint.rows6_176
#print axioms EffectiveMackeyGleason.Joint.rows6_176
#check EffectiveMackeyGleason.Joint.rows6_192
#print axioms EffectiveMackeyGleason.Joint.rows6_192
#check EffectiveMackeyGleason.Joint.rows6_208
#print axioms EffectiveMackeyGleason.Joint.rows6_208
#check EffectiveMackeyGleason.Joint.rows6_224
#print axioms EffectiveMackeyGleason.Joint.rows6_224
#check EffectiveMackeyGleason.Joint.rows6_240
#print axioms EffectiveMackeyGleason.Joint.rows6_240

audit_group_5
#check EffectiveMackeyGleason.Joint.rows6_256
#print axioms EffectiveMackeyGleason.Joint.rows6_256
#check EffectiveMackeyGleason.Joint.rows6_272
#print axioms EffectiveMackeyGleason.Joint.rows6_272
#check EffectiveMackeyGleason.Joint.rows6_288
#print axioms EffectiveMackeyGleason.Joint.rows6_288
#check EffectiveMackeyGleason.Joint.rows6_304
#print axioms EffectiveMackeyGleason.Joint.rows6_304
#check EffectiveMackeyGleason.Joint.rows6_320
#print axioms EffectiveMackeyGleason.Joint.rows6_320

audit_group_5
#check EffectiveMackeyGleason.Joint.rows6_336
#print axioms EffectiveMackeyGleason.Joint.rows6_336
#check EffectiveMackeyGleason.Joint.rows6_352
#print axioms EffectiveMackeyGleason.Joint.rows6_352
#check EffectiveMackeyGleason.Joint.rows6_368
#print axioms EffectiveMackeyGleason.Joint.rows6_368
#check EffectiveMackeyGleason.Joint.rows6_384
#print axioms EffectiveMackeyGleason.Joint.rows6_384
#check EffectiveMackeyGleason.Joint.rows6_400
#print axioms EffectiveMackeyGleason.Joint.rows6_400

audit_group_5
#check EffectiveMackeyGleason.Joint.rows6_416
#print axioms EffectiveMackeyGleason.Joint.rows6_416
#check EffectiveMackeyGleason.Joint.rows6_432
#print axioms EffectiveMackeyGleason.Joint.rows6_432
#check EffectiveMackeyGleason.Joint.rows6_448
#print axioms EffectiveMackeyGleason.Joint.rows6_448
#check EffectiveMackeyGleason.Joint.rows6_464
#print axioms EffectiveMackeyGleason.Joint.rows6_464
#check EffectiveMackeyGleason.Joint.rows6_480
#print axioms EffectiveMackeyGleason.Joint.rows6_480

audit_group_5
#check EffectiveMackeyGleason.Joint.rows6_496
#print axioms EffectiveMackeyGleason.Joint.rows6_496
#check EffectiveMackeyGleason.Joint.stage6
#print axioms EffectiveMackeyGleason.Joint.stage6
#check EffectiveMackeyGleason.Joint.rows7_0
#print axioms EffectiveMackeyGleason.Joint.rows7_0
#check EffectiveMackeyGleason.Joint.rows7_16
#print axioms EffectiveMackeyGleason.Joint.rows7_16
#check EffectiveMackeyGleason.Joint.rows7_32
#print axioms EffectiveMackeyGleason.Joint.rows7_32

audit_group_5
#check EffectiveMackeyGleason.Joint.rows7_48
#print axioms EffectiveMackeyGleason.Joint.rows7_48
#check EffectiveMackeyGleason.Joint.rows7_64
#print axioms EffectiveMackeyGleason.Joint.rows7_64
#check EffectiveMackeyGleason.Joint.rows7_80
#print axioms EffectiveMackeyGleason.Joint.rows7_80
#check EffectiveMackeyGleason.Joint.rows7_96
#print axioms EffectiveMackeyGleason.Joint.rows7_96
#check EffectiveMackeyGleason.Joint.rows7_112
#print axioms EffectiveMackeyGleason.Joint.rows7_112

audit_group_5
#check EffectiveMackeyGleason.Joint.rows7_128
#print axioms EffectiveMackeyGleason.Joint.rows7_128
#check EffectiveMackeyGleason.Joint.rows7_144
#print axioms EffectiveMackeyGleason.Joint.rows7_144
#check EffectiveMackeyGleason.Joint.rows7_160
#print axioms EffectiveMackeyGleason.Joint.rows7_160
#check EffectiveMackeyGleason.Joint.rows7_176
#print axioms EffectiveMackeyGleason.Joint.rows7_176
#check EffectiveMackeyGleason.Joint.rows7_192
#print axioms EffectiveMackeyGleason.Joint.rows7_192

audit_group_5
#check EffectiveMackeyGleason.Joint.rows7_208
#print axioms EffectiveMackeyGleason.Joint.rows7_208
#check EffectiveMackeyGleason.Joint.rows7_224
#print axioms EffectiveMackeyGleason.Joint.rows7_224
#check EffectiveMackeyGleason.Joint.rows7_240
#print axioms EffectiveMackeyGleason.Joint.rows7_240
#check EffectiveMackeyGleason.Joint.rows7_256
#print axioms EffectiveMackeyGleason.Joint.rows7_256
#check EffectiveMackeyGleason.Joint.rows7_272
#print axioms EffectiveMackeyGleason.Joint.rows7_272

audit_group_5
#check EffectiveMackeyGleason.Joint.rows7_288
#print axioms EffectiveMackeyGleason.Joint.rows7_288
#check EffectiveMackeyGleason.Joint.rows7_304
#print axioms EffectiveMackeyGleason.Joint.rows7_304
#check EffectiveMackeyGleason.Joint.rows7_320
#print axioms EffectiveMackeyGleason.Joint.rows7_320
#check EffectiveMackeyGleason.Joint.rows7_336
#print axioms EffectiveMackeyGleason.Joint.rows7_336
#check EffectiveMackeyGleason.Joint.rows7_352
#print axioms EffectiveMackeyGleason.Joint.rows7_352

audit_group_5
#check EffectiveMackeyGleason.Joint.rows7_368
#print axioms EffectiveMackeyGleason.Joint.rows7_368
#check EffectiveMackeyGleason.Joint.rows7_384
#print axioms EffectiveMackeyGleason.Joint.rows7_384
#check EffectiveMackeyGleason.Joint.rows7_400
#print axioms EffectiveMackeyGleason.Joint.rows7_400
#check EffectiveMackeyGleason.Joint.rows7_416
#print axioms EffectiveMackeyGleason.Joint.rows7_416
#check EffectiveMackeyGleason.Joint.rows7_432
#print axioms EffectiveMackeyGleason.Joint.rows7_432

audit_group_5
#check EffectiveMackeyGleason.Joint.rows7_448
#print axioms EffectiveMackeyGleason.Joint.rows7_448
#check EffectiveMackeyGleason.Joint.rows7_464
#print axioms EffectiveMackeyGleason.Joint.rows7_464
#check EffectiveMackeyGleason.Joint.rows7_480
#print axioms EffectiveMackeyGleason.Joint.rows7_480
#check EffectiveMackeyGleason.Joint.rows7_496
#print axioms EffectiveMackeyGleason.Joint.rows7_496
#check EffectiveMackeyGleason.Joint.stage7
#print axioms EffectiveMackeyGleason.Joint.stage7

audit_group_5
#check EffectiveMackeyGleason.Joint.mix_mono
#print axioms EffectiveMackeyGleason.Joint.mix_mono
#check EffectiveMackeyGleason.Joint.mix_zero
#print axioms EffectiveMackeyGleason.Joint.mix_zero
#check EffectiveMackeyGleason.Joint.mix_one
#print axioms EffectiveMackeyGleason.Joint.mix_one
#check EffectiveMackeyGleason.Joint.lower_triangle
#print axioms EffectiveMackeyGleason.Joint.lower_triangle
#check EffectiveMackeyGleason.Joint.upper_triangle
#print axioms EffectiveMackeyGleason.Joint.upper_triangle

audit_group_5
#check EffectiveMackeyGleason.Joint.strip_mix
#print axioms EffectiveMackeyGleason.Joint.strip_mix
#check EffectiveMackeyGleason.Joint.strip_roof
#print axioms EffectiveMackeyGleason.Joint.strip_roof
#check EffectiveMackeyGleason.Joint.sample_le
#print axioms EffectiveMackeyGleason.Joint.sample_le
#check EffectiveMackeyGleason.Joint.sampled_contraction
#print axioms EffectiveMackeyGleason.Joint.sampled_contraction
#check EMG.Jordan.Layers.compare
#print axioms EMG.Jordan.Layers.compare

audit_group_5
#check EMG.Jordan.addError
#print axioms EMG.Jordan.addError
#check EMG.Jordan.bridge
#print axioms EMG.Jordan.bridge
#check EMG.Jordan.PlaneCover.defect
#print axioms EMG.Jordan.PlaneCover.defect
#check EMG.Jordan.PlaneCover.quasi
#print axioms EMG.Jordan.PlaneCover.quasi
#check EMG.Jordan.PlaneCover.merge
#print axioms EMG.Jordan.PlaneCover.merge

audit_group_5
#check EMG.Jordan.PlaneCover.fixedFit
#print axioms EMG.Jordan.PlaneCover.fixedFit
#check EMG.Jordan.AlbertCover.compare
#print axioms EMG.Jordan.AlbertCover.compare
#check EMG.Jordan.AlbertCover.fit
#print axioms EMG.Jordan.AlbertCover.fit
#check EMG.Jordan.centralFit
#print axioms EMG.Jordan.centralFit
#check EMG.Jordan.planeCost
#print axioms EMG.Jordan.planeCost

audit_group_5
#check EMG.Jordan.exceptionalU
#print axioms EMG.Jordan.exceptionalU
#check EMG.Jordan.exceptionalB
#print axioms EMG.Jordan.exceptionalB
#check EMG.Jordan.jordanU
#print axioms EMG.Jordan.jordanU
#check EMG.Jordan.jordanB
#print axioms EMG.Jordan.jordanB
#check EMG.Jordan.reduction
#print axioms EMG.Jordan.reduction

audit_group_5
#check EMG.RegularGraph.expand_sum
#print axioms EMG.RegularGraph.expand_sum
#check EMG.RegularGraph.double_entry
#print axioms EMG.RegularGraph.double_entry
#check EMG.RegularGraph.double_simple
#print axioms EMG.RegularGraph.double_simple
#check EMG.RegularGraph.double_regular
#print axioms EMG.RegularGraph.double_regular
#check EMG.RegularGraph.energy_pair
#print axioms EMG.RegularGraph.energy_pair

audit_group_5
#check EMG.RegularGraph.adjacency_pair
#print axioms EMG.RegularGraph.adjacency_pair
#check EMG.RegularGraph.double_upper
#print axioms EMG.RegularGraph.double_upper
#check EMG.RegularGraph.complete_upper
#print axioms EMG.RegularGraph.complete_upper
#check EMG.RegularGraph.construct
#print axioms EMG.RegularGraph.construct
#check EMG.RegularGraph.family_of_signings
#print axioms EMG.RegularGraph.family_of_signings

audit_group_5
#check EMG.RegularGraph.boolean_correction
#print axioms EMG.RegularGraph.boolean_correction
#check EMG.linearize
#print axioms EMG.linearize
#check EMG.continuous_fit
#print axioms EMG.continuous_fit
#check EMG.row_cost
#print axioms EMG.row_cost
#check EMG.graph_balance
#print axioms EMG.graph_balance

audit_group_5
#check EMG.graph_kzero
#print axioms EMG.graph_kzero
#check EMG.Operator.no_two
#print axioms EMG.Operator.no_two
#check EMG.Operator.pair_fits
#print axioms EMG.Operator.pair_fits
#check EMG.Operator.estimate_of_conclusion
#print axioms EMG.Operator.estimate_of_conclusion
#check EMG.Operator.unrestricted_of_reduction
#print axioms EMG.Operator.unrestricted_of_reduction

audit_group_5
#check EMG.Operator.local_borel_of_reduction
#print axioms EMG.Operator.local_borel_of_reduction
#check EMG.Operator.proper_estimate
#print axioms EMG.Operator.proper_estimate
#check EMG.split_input
#print axioms EMG.split_input
#check EMG.quantitative_lift
#print axioms EMG.quantitative_lift
#check EMG.capacity_eq
#print axioms EMG.capacity_eq

audit_group_5
#check EMG.linear_constant
#print axioms EMG.linear_constant
#check EMG.dual_assembly
#print axioms EMG.dual_assembly
#check EMG.global_bound
#print axioms EMG.global_bound
#check EMG.infinite_bound_dual
#print axioms EMG.infinite_bound_dual
#check EMG.uniform_lift
#print axioms EMG.uniform_lift

audit_group_5
#check EMG.uniform_equivalence
#print axioms EMG.uniform_equivalence
#check EffectiveMackeyGleason.Matching.mate_twice
#print axioms EffectiveMackeyGleason.Matching.mate_twice
#check EffectiveMackeyGleason.Matching.fixed_unique
#print axioms EffectiveMackeyGleason.Matching.fixed_unique
#check EffectiveMackeyGleason.Matching.weight_pos
#print axioms EffectiveMackeyGleason.Matching.weight_pos
#check EffectiveMackeyGleason.Matching.total_weight
#print axioms EffectiveMackeyGleason.Matching.total_weight

audit_group_5
#check EffectiveMackeyGleason.Matching.prob_nonneg
#print axioms EffectiveMackeyGleason.Matching.prob_nonneg
#check EffectiveMackeyGleason.Matching.prob_perm
#print axioms EffectiveMackeyGleason.Matching.prob_perm
#check EffectiveMackeyGleason.Matching.row_sum
#print axioms EffectiveMackeyGleason.Matching.row_sum
#check EffectiveMackeyGleason.Matching.diagonal_sum
#print axioms EffectiveMackeyGleason.Matching.diagonal_sum
#check EffectiveMackeyGleason.Matching.diagonal_bound
#print axioms EffectiveMackeyGleason.Matching.diagonal_bound

audit_group_5
#check EffectiveMackeyGleason.Matching.off_equal
#print axioms EffectiveMackeyGleason.Matching.off_equal
#check EffectiveMackeyGleason.Matching.prob_bound_degree
#print axioms EffectiveMackeyGleason.Matching.prob_bound_degree
#check EffectiveMackeyGleason.Matching.prob_bound
#print axioms EffectiveMackeyGleason.Matching.prob_bound
#check EffectiveMackeyGleason.Matching.average_entry
#print axioms EffectiveMackeyGleason.Matching.average_entry
#check EffectiveMackeyGleason.Matching.centered_row
#print axioms EffectiveMackeyGleason.Matching.centered_row

audit_group_5
#check EffectiveMackeyGleason.Matching.random_matching_degree
#print axioms EffectiveMackeyGleason.Matching.random_matching_degree
#check EffectiveMackeyGleason.Matching.random_matching
#print axioms EffectiveMackeyGleason.Matching.random_matching
#check EffectiveMackeyGleason.Matching.sign_average
#print axioms EffectiveMackeyGleason.Matching.sign_average
#check EffectiveMackeyGleason.Matching.tag_mate
#print axioms EffectiveMackeyGleason.Matching.tag_mate
#check EffectiveMackeyGleason.Matching.tag_eq
#print axioms EffectiveMackeyGleason.Matching.tag_eq

audit_group_5
#check EffectiveMackeyGleason.Matching.signs_cancel
#print axioms EffectiveMackeyGleason.Matching.signs_cancel
#check EffectiveMackeyGleason.Matching.signed_matching_degree
#print axioms EffectiveMackeyGleason.Matching.signed_matching_degree
#check EffectiveMackeyGleason.Matching.signed_matching
#print axioms EffectiveMackeyGleason.Matching.signed_matching
#check EffectiveMackeyGleason.Matching.tail_offset
#print axioms EffectiveMackeyGleason.Matching.tail_offset
#check EffectiveMackeyGleason.Matching.trace_quadratic
#print axioms EffectiveMackeyGleason.Matching.trace_quadratic

audit_group_5
#check EffectiveMackeyGleason.Matching.signed_involution
#print axioms EffectiveMackeyGleason.Matching.signed_involution
#check EffectiveMackeyGleason.Matching.off_uniform
#print axioms EffectiveMackeyGleason.Matching.off_uniform
#check EffectiveMackeyGleason.Matching.off_sum
#print axioms EffectiveMackeyGleason.Matching.off_sum
#check EffectiveMackeyGleason.Matching.bias_bound
#print axioms EffectiveMackeyGleason.Matching.bias_bound
#check EMG.MatrixCut.weight
#print axioms EMG.MatrixCut.weight

audit_group_5
#check EMG.MatrixCut.identify
#print axioms EMG.MatrixCut.identify
#check EMG.MatrixCut.trace_mean
#print axioms EMG.MatrixCut.trace_mean
#check EMG.MatrixCut.rotate_projection
#print axioms EMG.MatrixCut.rotate_projection
#check EMG.MatrixCut.common
#print axioms EMG.MatrixCut.common
#check EffectiveMackeyGleason.Matching.cell_mul
#print axioms EffectiveMackeyGleason.Matching.cell_mul

audit_group_5
#check EffectiveMackeyGleason.Matching.cell_trace
#print axioms EffectiveMackeyGleason.Matching.cell_trace
#check EffectiveMackeyGleason.Matching.symmetry_sq
#print axioms EffectiveMackeyGleason.Matching.symmetry_sq
#check EffectiveMackeyGleason.Matching.symmetry_star
#print axioms EffectiveMackeyGleason.Matching.symmetry_star
#check EffectiveMackeyGleason.Matching.matching_trace_degree
#print axioms EffectiveMackeyGleason.Matching.matching_trace_degree
#check EffectiveMackeyGleason.Matching.matching_trace
#print axioms EffectiveMackeyGleason.Matching.matching_trace

audit_group_5
#check EffectiveMackeyGleason.Matching.projection_average_degree
#print axioms EffectiveMackeyGleason.Matching.projection_average_degree
#check EffectiveMackeyGleason.Matching.projection_average
#print axioms EffectiveMackeyGleason.Matching.projection_average
#check EMG.MatrixCut.rotated
#print axioms EMG.MatrixCut.rotated
#check EMG.MatrixCut.realize
#print axioms EMG.MatrixCut.realize
#check EMG.MatrixCut.matrix_compression
#print axioms EMG.MatrixCut.matrix_compression

audit_group_5
#check EMG.MatrixSpace.inducing
#print axioms EMG.MatrixSpace.inducing
#check EMG.MatrixSpace.outer_cont
#print axioms EMG.MatrixSpace.outer_cont
#check EMG.MatrixSpace.compact
#print axioms EMG.MatrixSpace.compact
#check EMG.MatrixSpace.trace_outer
#print axioms EMG.MatrixSpace.trace_outer
#check EMG.MatrixSpace.overlap_outer
#print axioms EMG.MatrixSpace.overlap_outer

audit_group_5
#check EMG.MatrixSpace.overlap_ket
#print axioms EMG.MatrixSpace.overlap_ket
#check EMG.MatrixSpace.symm
#print axioms EMG.MatrixSpace.symm
#check EMG.MatrixSpace.range
#print axioms EMG.MatrixSpace.range
#check EMG.MatrixSpace.cont
#print axioms EMG.MatrixSpace.cont
#check EMG.MatrixSpace.normalized
#print axioms EMG.MatrixSpace.normalized

audit_group_5
#check EMG.MatrixSpace.overlap
#print axioms EMG.MatrixSpace.overlap
#check EMG.MatrixSpace.projection_error
#print axioms EMG.MatrixSpace.projection_error
#check EMG.MatrixSpace.unit
#print axioms EMG.MatrixSpace.unit
#check EMG.MatrixSpace.chord
#print axioms EMG.MatrixSpace.chord
#check EMG.Compression.cutEnergy_nonneg
#print axioms EMG.Compression.cutEnergy_nonneg

audit_group_5
#check EMG.Compression.cutBlock_hermitian
#print axioms EMG.Compression.cutBlock_hermitian
#check EMG.Compression.hermitian_square_diag
#print axioms EMG.Compression.hermitian_square_diag
#check EMG.Compression.cutSide_sum
#print axioms EMG.Compression.cutSide_sum
#check EMG.Compression.cutSide_split
#print axioms EMG.Compression.cutSide_split
#check EMG.Compression.cutSide_card
#print axioms EMG.Compression.cutSide_card

audit_group_5
#check EMG.Compression.cutWeight_sum
#print axioms EMG.Compression.cutWeight_sum
#check EMG.Compression.cutBlock_trace
#print axioms EMG.Compression.cutBlock_trace
#check EMG.Compression.cutBlock_defect
#print axioms EMG.Compression.cutBlock_defect
#check EMG.Compression.cutEnergy_sum
#print axioms EMG.Compression.cutEnergy_sum
#check EMG.Compression.cutBlock_energy
#print axioms EMG.Compression.cutBlock_energy

audit_group_5
#check EMG.Compression.spectral_trace
#print axioms EMG.Compression.spectral_trace
#check EMG.Compression.spectral_square_diag
#print axioms EMG.Compression.spectral_square_diag
#check EMG.Compression.spectral_square
#print axioms EMG.Compression.spectral_square
#check EMG.Compression.projection_trace_rank
#print axioms EMG.Compression.projection_trace_rank
#check EMG.Compression.projection_psd
#print axioms EMG.Compression.projection_psd

audit_group_5
#check EMG.Compression.complement_idempotent
#print axioms EMG.Compression.complement_idempotent
#check EMG.Compression.cutBlock_rank
#print axioms EMG.Compression.cutBlock_rank
#check EMG.Compression.cutBlock_complement
#print axioms EMG.Compression.cutBlock_complement
#check EMG.Compression.spectral_complement
#print axioms EMG.Compression.spectral_complement
#check EMG.Compression.spectral_complement_rank
#print axioms EMG.Compression.spectral_complement_rank

audit_group_5
#check EMG.Compression.spectral_upper
#print axioms EMG.Compression.spectral_upper
#check EMG.Compression.spectralTail_antitone
#print axioms EMG.Compression.spectralTail_antitone
#check EMG.Compression.spectralTail_range
#print axioms EMG.Compression.spectralTail_range
#check EMG.Compression.cutBlock_spectrum
#print axioms EMG.Compression.cutBlock_spectrum
#check EMG.Compression.matrixMean_range
#print axioms EMG.Compression.matrixMean_range

audit_group_5
#check EMG.Compression.tail_rank
#print axioms EMG.Compression.tail_rank
#check EMG.Compression.tail_complement_rank
#print axioms EMG.Compression.tail_complement_rank
#check EMG.Compression.cutSide_pos
#print axioms EMG.Compression.cutSide_pos
#check EMG.Compression.cut_rank_ratio
#print axioms EMG.Compression.cut_rank_ratio
#check EMG.Compression.spectralTail_support
#print axioms EMG.Compression.spectralTail_support

audit_group_5
#check EMG.Compression.hermitian_diag_norm
#print axioms EMG.Compression.hermitian_diag_norm
#check EMG.Compression.offDiag_row
#print axioms EMG.Compression.offDiag_row
#check EMG.Compression.offDiag_sum
#print axioms EMG.Compression.offDiag_sum
#check EMG.Compression.diagVariance_eq
#print axioms EMG.Compression.diagVariance_eq
#check EMG.Compression.offDiag_variance
#print axioms EMG.Compression.offDiag_variance

audit_group_5
#check EMG.Compression.cutProj_hermitian
#print axioms EMG.Compression.cutProj_hermitian
#check EMG.Compression.cutProj_mul_self
#print axioms EMG.Compression.cutProj_mul_self
#check EMG.Compression.cutProj_add
#print axioms EMG.Compression.cutProj_add
#check EMG.Compression.cutProj_apply
#print axioms EMG.Compression.cutProj_apply
#check EMG.Compression.cutEnergy_trace
#print axioms EMG.Compression.cutEnergy_trace

audit_group_5
#check EMG.MatrixTransport.injective
#print axioms EMG.MatrixTransport.injective
#check EMG.MatrixTransport.column
#print axioms EMG.MatrixTransport.column
#check EMG.MatrixTransport.hs_le
#print axioms EMG.MatrixTransport.hs_le
#check EMG.MatrixTransport.hs_inj
#print axioms EMG.MatrixTransport.hs_inj
#check EMG.MatrixTransport.perfect
#print axioms EMG.MatrixTransport.perfect

audit_group_5
#check EMG.MatrixTransport.action
#print axioms EMG.MatrixTransport.action
#check EMG.MatrixTransport.dominance
#print axioms EMG.MatrixTransport.dominance
#check EMG.MatrixTransport.transport
#print axioms EMG.MatrixTransport.transport
#check EMG.MatrixTransport.strict
#print axioms EMG.MatrixTransport.strict
#check EMG.Reflected.tails_of_weights
#print axioms EMG.Reflected.tails_of_weights

audit_group_5
#check EMG.Reflected.distribution
#print axioms EMG.Reflected.distribution
#check EMG.Reflected.cyclic
#print axioms EMG.Reflected.cyclic
#check EMG.Reflected.trace_law
#print axioms EMG.Reflected.trace_law
#check EffectiveMackeyGleason.Mirror.power_cube
#print axioms EffectiveMackeyGleason.Mirror.power_cube
#check EffectiveMackeyGleason.Mirror.power_le_of_cube
#print axioms EffectiveMackeyGleason.Mirror.power_le_of_cube

audit_group_5
#check EffectiveMackeyGleason.Mirror.power_mix
#print axioms EffectiveMackeyGleason.Mirror.power_mix
#check EffectiveMackeyGleason.Mirror.F_antitone
#print axioms EffectiveMackeyGleason.Mirror.F_antitone
#check EffectiveMackeyGleason.Mirror.affine
#print axioms EffectiveMackeyGleason.Mirror.affine
#check EffectiveMackeyGleason.Mirror.integral_J
#print axioms EffectiveMackeyGleason.Mirror.integral_J
#check EffectiveMackeyGleason.Mirror.envelope_continuous
#print axioms EffectiveMackeyGleason.Mirror.envelope_continuous

audit_group_5
#check EffectiveMackeyGleason.Mirror.envelope_integral
#print axioms EffectiveMackeyGleason.Mirror.envelope_integral
#check EffectiveMackeyGleason.Mirror.mesh_index
#print axioms EffectiveMackeyGleason.Mirror.mesh_index
#check EffectiveMackeyGleason.Mirror.F_le_upper
#print axioms EffectiveMackeyGleason.Mirror.F_le_upper
#check EffectiveMackeyGleason.Mirror.envelope_bound
#print axioms EffectiveMackeyGleason.Mirror.envelope_bound
#check EffectiveMackeyGleason.Mirror.grid_envelope
#print axioms EffectiveMackeyGleason.Mirror.grid_envelope

audit_group_5
#check EffectiveMackeyGleason.Mirror.h_compl
#print axioms EffectiveMackeyGleason.Mirror.h_compl
#check EffectiveMackeyGleason.Mirror.h_nonneg
#print axioms EffectiveMackeyGleason.Mirror.h_nonneg
#check EffectiveMackeyGleason.Mirror.h_le_half
#print axioms EffectiveMackeyGleason.Mirror.h_le_half
#check EffectiveMackeyGleason.Mirror.h_pair
#print axioms EffectiveMackeyGleason.Mirror.h_pair
#check EffectiveMackeyGleason.Mirror.side_facts
#print axioms EffectiveMackeyGleason.Mirror.side_facts

audit_group_5
#check EffectiveMackeyGleason.Mirror.same_threshold
#print axioms EffectiveMackeyGleason.Mirror.same_threshold
#check EffectiveMackeyGleason.Mirror.fold_integral
#print axioms EffectiveMackeyGleason.Mirror.fold_integral
#check EffectiveMackeyGleason.Mirror.Tails.exceptions
#print axioms EffectiveMackeyGleason.Mirror.Tails.exceptions
#check EffectiveMackeyGleason.Mirror.Tails.mirror
#print axioms EffectiveMackeyGleason.Mirror.Tails.mirror
#check EffectiveMackeyGleason.Mirror.Tails.integrable
#print axioms EffectiveMackeyGleason.Mirror.Tails.integrable

audit_group_5
#check EffectiveMackeyGleason.Mirror.Tails.compare
#print axioms EffectiveMackeyGleason.Mirror.Tails.compare
#check EffectiveMackeyGleason.Mirror.Tails.no_loss
#print axioms EffectiveMackeyGleason.Mirror.Tails.no_loss
#check EffectiveMackeyGleason.Mirror.supporting_line
#print axioms EffectiveMackeyGleason.Mirror.supporting_line
#check EffectiveMackeyGleason.Mirror.spectral_contraction
#print axioms EffectiveMackeyGleason.Mirror.spectral_contraction
#check EffectiveMackeyGleason.Mirror.anticommutation
#print axioms EffectiveMackeyGleason.Mirror.anticommutation

audit_group_5
#check EffectiveMackeyGleason.Mirror.unitary_reflection
#print axioms EffectiveMackeyGleason.Mirror.unitary_reflection
#check EffectiveMackeyGleason.Mirror.flip_on_support
#print axioms EffectiveMackeyGleason.Mirror.flip_on_support
#check EffectiveMackeyGleason.Mirror.h_mono
#print axioms EffectiveMackeyGleason.Mirror.h_mono
#check EffectiveMackeyGleason.Mirror.rise_diff
#print axioms EffectiveMackeyGleason.Mirror.rise_diff
#check EffectiveMackeyGleason.Mirror.Tails.right_grid
#print axioms EffectiveMackeyGleason.Mirror.Tails.right_grid

audit_group_5
#check EffectiveMackeyGleason.Mirror.small_mass
#print axioms EffectiveMackeyGleason.Mirror.small_mass
#check EffectiveMackeyGleason.Mirror.sampled_contraction
#print axioms EffectiveMackeyGleason.Mirror.sampled_contraction
#check EffectiveMackeyGleason.Mirror.Tails.mean
#print axioms EffectiveMackeyGleason.Mirror.Tails.mean
#check EffectiveMackeyGleason.Mirror.Tails.moment_eq
#print axioms EffectiveMackeyGleason.Mirror.Tails.moment_eq
#check EffectiveMackeyGleason.Mirror.trace_defect
#print axioms EffectiveMackeyGleason.Mirror.trace_defect

audit_group_5
#check EffectiveMackeyGleason.Mirror.centered_trace
#print axioms EffectiveMackeyGleason.Mirror.centered_trace
#check EffectiveMackeyGleason.Mirror.pinched_second
#print axioms EffectiveMackeyGleason.Mirror.pinched_second
#check EffectiveMackeyGleason.Mirror.operator_moment
#print axioms EffectiveMackeyGleason.Mirror.operator_moment
#check EffectiveMackeyGleason.Mirror.reflected_trace
#print axioms EffectiveMackeyGleason.Mirror.reflected_trace
#check EffectiveMackeyGleason.Mirror.spectral_tails
#print axioms EffectiveMackeyGleason.Mirror.spectral_tails

audit_group_5
#check EMG.Sync.expected
#print axioms EMG.Sync.expected
#check EMG.Sync.terminal_variance
#print axioms EMG.Sync.terminal_variance
#check EffectiveMackeyGleason.MirrorGrid.single
#print axioms EffectiveMackeyGleason.MirrorGrid.single
#check EffectiveMackeyGleason.MirrorGrid.join
#print axioms EffectiveMackeyGleason.MirrorGrid.join
#check EffectiveMackeyGleason.MirrorGrid.rows000to016
#print axioms EffectiveMackeyGleason.MirrorGrid.rows000to016

audit_group_5
#check EffectiveMackeyGleason.MirrorGrid.rows016to032
#print axioms EffectiveMackeyGleason.MirrorGrid.rows016to032
#check EffectiveMackeyGleason.MirrorGrid.rows000to032
#print axioms EffectiveMackeyGleason.MirrorGrid.rows000to032
#check EffectiveMackeyGleason.MirrorGrid.rows032to048
#print axioms EffectiveMackeyGleason.MirrorGrid.rows032to048
#check EffectiveMackeyGleason.MirrorGrid.rows048to064
#print axioms EffectiveMackeyGleason.MirrorGrid.rows048to064
#check EffectiveMackeyGleason.MirrorGrid.rows032to064
#print axioms EffectiveMackeyGleason.MirrorGrid.rows032to064

audit_group_5
#check EffectiveMackeyGleason.MirrorGrid.rows000to064
#print axioms EffectiveMackeyGleason.MirrorGrid.rows000to064
#check EffectiveMackeyGleason.MirrorGrid.rows064to080
#print axioms EffectiveMackeyGleason.MirrorGrid.rows064to080
#check EffectiveMackeyGleason.MirrorGrid.rows080to096
#print axioms EffectiveMackeyGleason.MirrorGrid.rows080to096
#check EffectiveMackeyGleason.MirrorGrid.rows064to096
#print axioms EffectiveMackeyGleason.MirrorGrid.rows064to096
#check EffectiveMackeyGleason.MirrorGrid.rows096to112
#print axioms EffectiveMackeyGleason.MirrorGrid.rows096to112

audit_group_5
#check EffectiveMackeyGleason.MirrorGrid.rows112to128
#print axioms EffectiveMackeyGleason.MirrorGrid.rows112to128
#check EffectiveMackeyGleason.MirrorGrid.rows096to128
#print axioms EffectiveMackeyGleason.MirrorGrid.rows096to128
#check EffectiveMackeyGleason.MirrorGrid.rows064to128
#print axioms EffectiveMackeyGleason.MirrorGrid.rows064to128
#check EffectiveMackeyGleason.MirrorGrid.rows000to128
#print axioms EffectiveMackeyGleason.MirrorGrid.rows000to128
#check EffectiveMackeyGleason.MirrorGrid.rows128to144
#print axioms EffectiveMackeyGleason.MirrorGrid.rows128to144

audit_group_5
#check EffectiveMackeyGleason.MirrorGrid.rows144to160
#print axioms EffectiveMackeyGleason.MirrorGrid.rows144to160
#check EffectiveMackeyGleason.MirrorGrid.rows128to160
#print axioms EffectiveMackeyGleason.MirrorGrid.rows128to160
#check EffectiveMackeyGleason.MirrorGrid.rows160to176
#print axioms EffectiveMackeyGleason.MirrorGrid.rows160to176
#check EffectiveMackeyGleason.MirrorGrid.rows176to192
#print axioms EffectiveMackeyGleason.MirrorGrid.rows176to192
#check EffectiveMackeyGleason.MirrorGrid.rows160to192
#print axioms EffectiveMackeyGleason.MirrorGrid.rows160to192

audit_group_5
#check EffectiveMackeyGleason.MirrorGrid.rows128to192
#print axioms EffectiveMackeyGleason.MirrorGrid.rows128to192
#check EffectiveMackeyGleason.MirrorGrid.rows192to208
#print axioms EffectiveMackeyGleason.MirrorGrid.rows192to208
#check EffectiveMackeyGleason.MirrorGrid.rows208to224
#print axioms EffectiveMackeyGleason.MirrorGrid.rows208to224
#check EffectiveMackeyGleason.MirrorGrid.rows192to224
#print axioms EffectiveMackeyGleason.MirrorGrid.rows192to224
#check EffectiveMackeyGleason.MirrorGrid.rows224to240
#print axioms EffectiveMackeyGleason.MirrorGrid.rows224to240

audit_group_5
#check EffectiveMackeyGleason.MirrorGrid.rows240to256
#print axioms EffectiveMackeyGleason.MirrorGrid.rows240to256
#check EffectiveMackeyGleason.MirrorGrid.rows224to256
#print axioms EffectiveMackeyGleason.MirrorGrid.rows224to256
#check EffectiveMackeyGleason.MirrorGrid.rows192to256
#print axioms EffectiveMackeyGleason.MirrorGrid.rows192to256
#check EffectiveMackeyGleason.MirrorGrid.rows128to256
#print axioms EffectiveMackeyGleason.MirrorGrid.rows128to256
#check EffectiveMackeyGleason.MirrorGrid.rows000to256
#print axioms EffectiveMackeyGleason.MirrorGrid.rows000to256

audit_group_5
#check EffectiveMackeyGleason.MirrorGrid.rows256to272
#print axioms EffectiveMackeyGleason.MirrorGrid.rows256to272
#check EffectiveMackeyGleason.MirrorGrid.rows272to288
#print axioms EffectiveMackeyGleason.MirrorGrid.rows272to288
#check EffectiveMackeyGleason.MirrorGrid.rows256to288
#print axioms EffectiveMackeyGleason.MirrorGrid.rows256to288
#check EffectiveMackeyGleason.MirrorGrid.rows288to304
#print axioms EffectiveMackeyGleason.MirrorGrid.rows288to304
#check EffectiveMackeyGleason.MirrorGrid.rows304to320
#print axioms EffectiveMackeyGleason.MirrorGrid.rows304to320

audit_group_5
#check EffectiveMackeyGleason.MirrorGrid.rows288to320
#print axioms EffectiveMackeyGleason.MirrorGrid.rows288to320
#check EffectiveMackeyGleason.MirrorGrid.rows256to320
#print axioms EffectiveMackeyGleason.MirrorGrid.rows256to320
#check EffectiveMackeyGleason.MirrorGrid.rows320to336
#print axioms EffectiveMackeyGleason.MirrorGrid.rows320to336
#check EffectiveMackeyGleason.MirrorGrid.rows336to352
#print axioms EffectiveMackeyGleason.MirrorGrid.rows336to352
#check EffectiveMackeyGleason.MirrorGrid.rows320to352
#print axioms EffectiveMackeyGleason.MirrorGrid.rows320to352

audit_group_5
#check EffectiveMackeyGleason.MirrorGrid.rows352to368
#print axioms EffectiveMackeyGleason.MirrorGrid.rows352to368
#check EffectiveMackeyGleason.MirrorGrid.rows368to384
#print axioms EffectiveMackeyGleason.MirrorGrid.rows368to384
#check EffectiveMackeyGleason.MirrorGrid.rows352to384
#print axioms EffectiveMackeyGleason.MirrorGrid.rows352to384
#check EffectiveMackeyGleason.MirrorGrid.rows320to384
#print axioms EffectiveMackeyGleason.MirrorGrid.rows320to384
#check EffectiveMackeyGleason.MirrorGrid.rows256to384
#print axioms EffectiveMackeyGleason.MirrorGrid.rows256to384

audit_group_5
#check EffectiveMackeyGleason.MirrorGrid.rows384to400
#print axioms EffectiveMackeyGleason.MirrorGrid.rows384to400
#check EffectiveMackeyGleason.MirrorGrid.rows400to416
#print axioms EffectiveMackeyGleason.MirrorGrid.rows400to416
#check EffectiveMackeyGleason.MirrorGrid.rows384to416
#print axioms EffectiveMackeyGleason.MirrorGrid.rows384to416
#check EffectiveMackeyGleason.MirrorGrid.rows416to432
#print axioms EffectiveMackeyGleason.MirrorGrid.rows416to432
#check EffectiveMackeyGleason.MirrorGrid.rows432to448
#print axioms EffectiveMackeyGleason.MirrorGrid.rows432to448

audit_group_5
#check EffectiveMackeyGleason.MirrorGrid.rows416to448
#print axioms EffectiveMackeyGleason.MirrorGrid.rows416to448
#check EffectiveMackeyGleason.MirrorGrid.rows384to448
#print axioms EffectiveMackeyGleason.MirrorGrid.rows384to448
#check EffectiveMackeyGleason.MirrorGrid.rows448to464
#print axioms EffectiveMackeyGleason.MirrorGrid.rows448to464
#check EffectiveMackeyGleason.MirrorGrid.rows464to480
#print axioms EffectiveMackeyGleason.MirrorGrid.rows464to480
#check EffectiveMackeyGleason.MirrorGrid.rows448to480
#print axioms EffectiveMackeyGleason.MirrorGrid.rows448to480

audit_group_5
#check EffectiveMackeyGleason.MirrorGrid.rows480to496
#print axioms EffectiveMackeyGleason.MirrorGrid.rows480to496
#check EffectiveMackeyGleason.MirrorGrid.rows496to512
#print axioms EffectiveMackeyGleason.MirrorGrid.rows496to512
#check EffectiveMackeyGleason.MirrorGrid.rows480to512
#print axioms EffectiveMackeyGleason.MirrorGrid.rows480to512
#check EffectiveMackeyGleason.MirrorGrid.rows448to512
#print axioms EffectiveMackeyGleason.MirrorGrid.rows448to512
#check EffectiveMackeyGleason.MirrorGrid.rows384to512
#print axioms EffectiveMackeyGleason.MirrorGrid.rows384to512

audit_group_5
#check EffectiveMackeyGleason.MirrorGrid.rows256to512
#print axioms EffectiveMackeyGleason.MirrorGrid.rows256to512
#check EffectiveMackeyGleason.MirrorGrid.rows000to512
#print axioms EffectiveMackeyGleason.MirrorGrid.rows000to512
#check EffectiveMackeyGleason.MirrorGrid.checked_rows
#print axioms EffectiveMackeyGleason.MirrorGrid.checked_rows
#check EffectiveMackeyGleason.MirrorGrid.exists_cube
#print axioms EffectiveMackeyGleason.MirrorGrid.exists_cube
#check EffectiveMackeyGleason.MirrorGrid.cubeUp_spec
#print axioms EffectiveMackeyGleason.MirrorGrid.cubeUp_spec

audit_group_5
#check EffectiveMackeyGleason.MirrorGrid.cubeUp_min
#print axioms EffectiveMackeyGleason.MirrorGrid.cubeUp_min
#check EffectiveMackeyGleason.MirrorGrid.cubeUp_lower
#print axioms EffectiveMackeyGleason.MirrorGrid.cubeUp_lower
#check EffectiveMackeyGleason.MirrorGrid.cubeUp_cube
#print axioms EffectiveMackeyGleason.MirrorGrid.cubeUp_cube
#check EffectiveMackeyGleason.MirrorGrid.Y_formula
#print axioms EffectiveMackeyGleason.MirrorGrid.Y_formula
#check EffectiveMackeyGleason.MirrorGrid.Y_zero
#print axioms EffectiveMackeyGleason.MirrorGrid.Y_zero

audit_group_5
#check EffectiveMackeyGleason.MirrorGrid.max_scale
#print axioms EffectiveMackeyGleason.MirrorGrid.max_scale
#check EffectiveMackeyGleason.MirrorGrid.T_formula
#print axioms EffectiveMackeyGleason.MirrorGrid.T_formula
#check EffectiveMackeyGleason.MirrorGrid.block_sum
#print axioms EffectiveMackeyGleason.MirrorGrid.block_sum
#check EffectiveMackeyGleason.MirrorGrid.block_all
#print axioms EffectiveMackeyGleason.MirrorGrid.block_all
#check EffectiveMackeyGleason.MirrorGrid.err_root
#print axioms EffectiveMackeyGleason.MirrorGrid.err_root

audit_group_5
#check EffectiveMackeyGleason.MirrorGrid.read_height
#print axioms EffectiveMackeyGleason.MirrorGrid.read_height
#check EffectiveMackeyGleason.MirrorGrid.total_sum
#print axioms EffectiveMackeyGleason.MirrorGrid.total_sum
#check EffectiveMackeyGleason.MirrorGrid.t_pos
#print axioms EffectiveMackeyGleason.MirrorGrid.t_pos
#check EffectiveMackeyGleason.MirrorGrid.T_pos
#print axioms EffectiveMackeyGleason.MirrorGrid.T_pos
#check EffectiveMackeyGleason.MirrorGrid.P_pos
#print axioms EffectiveMackeyGleason.MirrorGrid.P_pos

audit_group_5
#check EffectiveMackeyGleason.MirrorGrid.hinge
#print axioms EffectiveMackeyGleason.MirrorGrid.hinge
#check EffectiveMackeyGleason.MirrorGrid.T_eq
#print axioms EffectiveMackeyGleason.MirrorGrid.T_eq
#check EffectiveMackeyGleason.MirrorGrid.Y_eq
#print axioms EffectiveMackeyGleason.MirrorGrid.Y_eq
#check EffectiveMackeyGleason.MirrorGrid.J_eq
#print axioms EffectiveMackeyGleason.MirrorGrid.J_eq
#check EffectiveMackeyGleason.MirrorGrid.J_sum
#print axioms EffectiveMackeyGleason.MirrorGrid.J_sum

audit_group_5
#check EffectiveMackeyGleason.MirrorGrid.cleared
#print axioms EffectiveMackeyGleason.MirrorGrid.cleared
#check EffectiveMackeyGleason.MirrorGrid.combine
#print axioms EffectiveMackeyGleason.MirrorGrid.combine
#check EffectiveMackeyGleason.MirrorGrid.cost_eq
#print axioms EffectiveMackeyGleason.MirrorGrid.cost_eq
#check EffectiveMackeyGleason.MirrorGrid.grid_bound
#print axioms EffectiveMackeyGleason.MirrorGrid.grid_bound
#check EffectiveMackeyGleason.Mirror.cast_J
#print axioms EffectiveMackeyGleason.Mirror.cast_J

audit_group_5
#check EffectiveMackeyGleason.Mirror.cast_cost
#print axioms EffectiveMackeyGleason.Mirror.cast_cost
#check EffectiveMackeyGleason.Mirror.slope_le
#print axioms EffectiveMackeyGleason.Mirror.slope_le
#check EffectiveMackeyGleason.Mirror.root_bound
#print axioms EffectiveMackeyGleason.Mirror.root_bound
#check EffectiveMackeyGleason.Mirror.upper_le_Y
#print axioms EffectiveMackeyGleason.Mirror.upper_le_Y
#check EffectiveMackeyGleason.Mirror.grid_cell
#print axioms EffectiveMackeyGleason.Mirror.grid_cell

audit_group_5
#check EffectiveMackeyGleason.Mirror.grid_verified
#print axioms EffectiveMackeyGleason.Mirror.grid_verified
#check EffectiveMackeyGleason.Mirror.spectral_contraction_verified
#print axioms EffectiveMackeyGleason.Mirror.spectral_contraction_verified
#check EffectiveMackeyGleason.Mirror.sampled_contraction_verified
#print axioms EffectiveMackeyGleason.Mirror.sampled_contraction_verified
#check EffectiveMackeyGleason.Mirror.common_cut_verified
#print axioms EffectiveMackeyGleason.Mirror.common_cut_verified
#check EMG.TightCharge.Pairing.binomial_mode_bound
#print axioms EMG.TightCharge.Pairing.binomial_mode_bound

audit_group_5
#check EMG.TightCharge.Pairing.binomial_sum_bounds
#print axioms EMG.TightCharge.Pairing.binomial_sum_bounds
#check EMG.TightCharge.Pairing.choose_entropy
#print axioms EMG.TightCharge.Pairing.choose_entropy
#check EMG.TightCharge.Pairing.size_bounds
#print axioms EMG.TightCharge.Pairing.size_bounds
#check EMG.TightCharge.Pairing.small_iff
#print axioms EMG.TightCharge.Pairing.small_iff
#check EMG.TightCharge.Pairing.sum_sizes
#print axioms EMG.TightCharge.Pairing.sum_sizes

audit_group_5
#check EMG.TightCharge.Pairing.scalar_bound
#print axioms EMG.TightCharge.Pairing.scalar_bound
#check EMG.TightCharge.Pairing.exponential_bound
#print axioms EMG.TightCharge.Pairing.exponential_bound
#check EMG.TightCharge.Pairing.cut_budget
#print axioms EMG.TightCharge.Pairing.cut_budget
#check EMG.TightCharge.Pairing.uniform_budget
#print axioms EMG.TightCharge.Pairing.uniform_budget
#check EMG.TightCharge.Pairing.ray_mul_log
#print axioms EMG.TightCharge.Pairing.ray_mul_log

audit_group_5
#check EMG.TightCharge.Pairing.ray_formula
#print axioms EMG.TightCharge.Pairing.ray_formula
#check EMG.TightCharge.Pairing.ray_hasDerivAt
#print axioms EMG.TightCharge.Pairing.ray_hasDerivAt
#check EMG.TightCharge.Pairing.ray_hasDerivAt_second
#print axioms EMG.TightCharge.Pairing.ray_hasDerivAt_second
#check EMG.TightCharge.Pairing.ray_concave
#print axioms EMG.TightCharge.Pairing.ray_concave
#check EMG.TightCharge.Pairing.concave_bound
#print axioms EMG.TightCharge.Pairing.concave_bound

audit_group_5
#check EMG.TightCharge.Pairing.uniform
#print axioms EMG.TightCharge.Pairing.uniform
#check EMG.TightCharge.Pairing.count_test
#print axioms EMG.TightCharge.Pairing.count_test
#check EMG.TightCharge.Pairing.normalization
#print axioms EMG.TightCharge.Pairing.normalization
#check EMG.TightCharge.Pairing.union_bound
#print axioms EMG.TightCharge.Pairing.union_bound
#check EMG.TightCharge.Pairing.large_orders
#print axioms EMG.TightCharge.Pairing.large_orders

audit_group_5
#check EMG.TightCharge.Pairing.endpoint_log_ratio
#print axioms EMG.TightCharge.Pairing.endpoint_log_ratio
#check EMG.TightCharge.Pairing.endpoint_bound
#print axioms EMG.TightCharge.Pairing.endpoint_bound
#check EMG.TightCharge.entropy_surplus
#print axioms EMG.TightCharge.entropy_surplus
#check EMG.TightCharge.pairing_exists
#print axioms EMG.TightCharge.pairing_exists
#check EMG.TightCharge.family
#print axioms EMG.TightCharge.family

audit_group_5
#check EMG.TightCharge.Pairing.excess_reflection
#print axioms EMG.TightCharge.Pairing.excess_reflection
#check EMG.TightCharge.Pairing.hasDerivAt_L_comp
#print axioms EMG.TightCharge.Pairing.hasDerivAt_L_comp
#check EMG.TightCharge.Pairing.excess_hasDerivAt
#print axioms EMG.TightCharge.Pairing.excess_hasDerivAt
#check EMG.TightCharge.Pairing.excess_deriv_nonneg
#print axioms EMG.TightCharge.Pairing.excess_deriv_nonneg
#check EMG.TightCharge.Pairing.excess_left_monotone
#print axioms EMG.TightCharge.Pairing.excess_left_monotone

audit_group_5
#check EMG.TightCharge.Pairing.symmetric_bound
#print axioms EMG.TightCharge.Pairing.symmetric_bound
#check EMG.TightCharge.Pairing.block_size
#print axioms EMG.TightCharge.Pairing.block_size
#check EMG.TightCharge.Pairing.mem_pull
#print axioms EMG.TightCharge.Pairing.mem_pull
#check EMG.TightCharge.Pairing.degree_count
#print axioms EMG.TightCharge.Pairing.degree_count
#check EMG.TightCharge.Pairing.boundary_eq
#print axioms EMG.TightCharge.Pairing.boundary_eq

audit_group_5
#check EMG.TightCharge.Pairing.construct
#print axioms EMG.TightCharge.Pairing.construct
#check EMG.TightCharge.Pairing.saddle_weights
#print axioms EMG.TightCharge.Pairing.saddle_weights
#check EMG.TightCharge.Pairing.saddle_cost
#print axioms EMG.TightCharge.Pairing.saddle_cost
#check EMG.TightCharge.Pairing.saddle_power
#print axioms EMG.TightCharge.Pairing.saddle_power
#check EMG.TightCharge.Pairing.failure_exp
#print axioms EMG.TightCharge.Pairing.failure_exp

audit_group_5
#check EMG.TightCharge.Pairing.scaled_choose
#print axioms EMG.TightCharge.Pairing.scaled_choose
#check EMG.TightCharge.Pairing.small_cut
#print axioms EMG.TightCharge.Pairing.small_cut
#check EMG.TightCharge.Pairing.small_mass
#print axioms EMG.TightCharge.Pairing.small_mass
#check EMG.TightCharge.Pairing.geometric_budget
#print axioms EMG.TightCharge.Pairing.geometric_budget
#check EMG.TightCharge.Pairing.large_cuts_suffice
#print axioms EMG.TightCharge.Pairing.large_cuts_suffice

audit_group_5
#check EMG.TightCharge.Pairing.pattern_injective
#print axioms EMG.TightCharge.Pairing.pattern_injective
#check EMG.TightCharge.Pairing.weight_product
#print axioms EMG.TightCharge.Pairing.weight_product
#check EMG.TightCharge.Pairing.partition_sum
#print axioms EMG.TightCharge.Pairing.partition_sum
#check EMG.TightCharge.Pairing.failure_estimate
#print axioms EMG.TightCharge.Pairing.failure_estimate
#check EMG.Compression.threshold_integral
#print axioms EMG.Compression.threshold_integral

audit_group_5
#check EMG.Compression.threshold_integrable
#print axioms EMG.Compression.threshold_integrable
#check EMG.Compression.linear_integral
#print axioms EMG.Compression.linear_integral
#check EMG.Compression.spectralTail_integral
#print axioms EMG.Compression.spectralTail_integral
#check EMG.Compression.spectralTail_mean
#print axioms EMG.Compression.spectralTail_mean
#check EMG.Compression.spectralTail_corr
#print axioms EMG.Compression.spectralTail_corr

audit_group_5
#check EMG.Compression.cutWeight_normalize
#print axioms EMG.Compression.cutWeight_normalize
#check EMG.Compression.spectral_mean
#print axioms EMG.Compression.spectral_mean
#check EMG.Compression.spectral_correlation
#print axioms EMG.Compression.spectral_correlation
#check EMG.Compression.tail_comp_integrable
#print axioms EMG.Compression.tail_comp_integrable
#check EMG.Compression.h_continuous
#print axioms EMG.Compression.h_continuous

audit_group_5
#check EMG.Compression.child_affine
#print axioms EMG.Compression.child_affine
#check EMG.Compression.matrix_momentLaw
#print axioms EMG.Compression.matrix_momentLaw
#check EMG.Compression.matrix_variance
#print axioms EMG.Compression.matrix_variance
#check EMG.Compression.tailMesh_bound
#print axioms EMG.Compression.tailMesh_bound
#check EMG.Compression.matrix_mesh
#print axioms EMG.Compression.matrix_mesh

audit_group_5
#check EMG.Network.Ramanujan.barrierZero
#print axioms EMG.Network.Ramanujan.barrierZero
#check EMG.Network.Ramanujan.barrierExpansion
#print axioms EMG.Network.Ramanujan.barrierExpansion
#check EMG.Network.Ramanujan.preserve
#print axioms EMG.Network.Ramanujan.preserve
#check EMG.Network.Ramanujan.affine_diff
#print axioms EMG.Network.Ramanujan.affine_diff
#check EMG.Network.Ramanujan.affine_transform
#print axioms EMG.Network.Ramanujan.affine_transform

audit_group_5
#check EMG.Network.Ramanujan.contract_affine
#print axioms EMG.Network.Ramanujan.contract_affine
#check EMG.Network.Ramanujan.contract_stable
#print axioms EMG.Network.Ramanujan.contract_stable
#check EMG.Network.Ramanujan.contract_pair
#print axioms EMG.Network.Ramanujan.contract_pair
#check EMG.Network.Ramanujan.contract_diff
#print axioms EMG.Network.Ramanujan.contract_diff
#check EMG.Network.Ramanujan.contract_transform
#print axioms EMG.Network.Ramanujan.contract_transform

audit_group_5
#check EMG.Network.Expanders.degreeSum
#print axioms EMG.Network.Expanders.degreeSum
#check EMG.Network.Expanders.graphEnergy
#print axioms EMG.Network.Expanders.graphEnergy
#check EMG.Network.Expanders.scalarGap
#print axioms EMG.Network.Expanders.scalarGap
#check EMG.Network.Ramanujan.average_degree
#print axioms EMG.Network.Ramanujan.average_degree
#check EMG.Network.Ramanujan.mix_eval
#print axioms EMG.Network.Ramanujan.mix_eval

audit_group_5
#check EMG.Network.Ramanujan.average_eval
#print axioms EMG.Network.Ramanujan.average_eval
#check EMG.Network.Ramanujan.average_matching
#print axioms EMG.Network.Ramanujan.average_matching
#check EMG.Network.Ramanujan.average_rooted
#print axioms EMG.Network.Ramanujan.average_rooted
#check EMG.Network.Ramanujan.mixture_rooted
#print axioms EMG.Network.Ramanujan.mixture_rooted
#check EMG.Network.Ramanujan.FiberDegree.count
#print axioms EMG.Network.Ramanujan.FiberDegree.count

audit_group_5
#check EMG.Network.Ramanujan.FiberDegree.total
#print axioms EMG.Network.Ramanujan.FiberDegree.total
#check EMG.Network.Ramanujan.FiberDegree.remove
#print axioms EMG.Network.Ramanujan.FiberDegree.remove
#check EMG.Network.Ramanujan.FiberDegree.image_one
#print axioms EMG.Network.Ramanujan.FiberDegree.image_one
#check EMG.Network.Ramanujan.FiberDegree.matching
#print axioms EMG.Network.Ramanujan.FiberDegree.matching
#check EMG.Network.Ramanujan.FiberDegree.decompose
#print axioms EMG.Network.Ramanujan.FiberDegree.decompose

audit_group_5
#check EMG.Network.Ramanujan.konig
#print axioms EMG.Network.Ramanujan.konig
#check EMG.Network.Ramanujan.onSide_eq
#print axioms EMG.Network.Ramanujan.onSide_eq
#check EMG.Network.Ramanujan.side_degree
#print axioms EMG.Network.Ramanujan.side_degree
#check EMG.Network.Ramanujan.side_unique
#print axioms EMG.Network.Ramanujan.side_unique
#check EMG.Network.Ramanujan.konigUnoriented
#print axioms EMG.Network.Ramanujan.konigUnoriented

audit_group_5
#check EMG.Network.Ramanujan.factorDegree
#print axioms EMG.Network.Ramanujan.factorDegree
#check EMG.Network.Ramanujan.konigGraph
#print axioms EMG.Network.Ramanujan.konigGraph
#check EMG.Network.Ramanujan.konigFactors
#print axioms EMG.Network.Ramanujan.konigFactors
#check EMG.Network.Ramanujan.RealEigenvector.form
#print axioms EMG.Network.Ramanujan.RealEigenvector.form
#check EMG.Network.Ramanujan.RealEigenvector.sum_eq_zero
#print axioms EMG.Network.Ramanujan.RealEigenvector.sum_eq_zero

audit_group_5
#check EMG.Network.Ramanujan.RealEigenvector.side_eq_zero
#print axioms EMG.Network.Ramanujan.RealEigenvector.side_eq_zero
#check EMG.Network.Ramanujan.eigenvalue_bound
#print axioms EMG.Network.Ramanujan.eigenvalue_bound
#check EMG.Network.Ramanujan.realSplits
#print axioms EMG.Network.Ramanujan.realSplits
#check EMG.Network.Ramanujan.factorBounds
#print axioms EMG.Network.Ramanujan.factorBounds
#check EMG.Network.Ramanujan.rayBound
#print axioms EMG.Network.Ramanujan.rayBound

audit_group_5
#check EMG.Network.Ramanujan.eventualPositive
#print axioms EMG.Network.Ramanujan.eventualPositive
#check EMG.Network.Ramanujan.endpointPositive
#print axioms EMG.Network.Ramanujan.endpointPositive
#check EMG.Network.Ramanujan.select
#print axioms EMG.Network.Ramanujan.select
#check EMG.Network.Ramanujan.Stage.double
#print axioms EMG.Network.Ramanujan.Stage.double
#check EMG.Network.Ramanujan.stages
#print axioms EMG.Network.Ramanujan.stages

audit_group_5
#check EMG.Network.Ramanujan.stageOfSupply
#print axioms EMG.Network.Ramanujan.stageOfSupply
#check EMG.Network.Ramanujan.mssOfSupply
#print axioms EMG.Network.Ramanujan.mssOfSupply
#check EMG.Network.Ramanujan.regularOfSum
#print axioms EMG.Network.Ramanujan.regularOfSum
#check EMG.Network.Ramanujan.noLoops
#print axioms EMG.Network.Ramanujan.noLoops
#check EMG.Network.Ramanujan.incidentBound
#print axioms EMG.Network.Ramanujan.incidentBound

audit_group_5
#check EMG.Network.Ramanujan.liftedRegular
#print axioms EMG.Network.Ramanujan.liftedRegular
#check EMG.Network.Ramanujan.completeRegular
#print axioms EMG.Network.Ramanujan.completeRegular
#check EMG.Network.Ramanujan.completeUpper
#print axioms EMG.Network.Ramanujan.completeUpper
#check EMG.Network.Ramanujan.liftedUpper
#print axioms EMG.Network.Ramanujan.liftedUpper
#check EMG.Network.Ramanujan.twoSidedOfUpper
#print axioms EMG.Network.Ramanujan.twoSidedOfUpper

audit_group_5
#check EMG.Network.Ramanujan.renameRegular
#print axioms EMG.Network.Ramanujan.renameRegular
#check EMG.Network.Ramanujan.renameUpper
#print axioms EMG.Network.Ramanujan.renameUpper
#check EMG.Network.Ramanujan.completeSimple
#print axioms EMG.Network.Ramanujan.completeSimple
#check EMG.Network.Ramanujan.Simple.renameGraph
#print axioms EMG.Network.Ramanujan.Simple.renameGraph
#check EMG.Network.Ramanujan.Simple.lift
#print axioms EMG.Network.Ramanujan.Simple.lift

audit_group_5
#check EMG.Network.Ramanujan.countSide
#print axioms EMG.Network.Ramanujan.countSide
#check EMG.Network.Ramanujan.completeBalanced
#print axioms EMG.Network.Ramanujan.completeBalanced
#check EMG.Network.Ramanujan.Balanced.renameGraph
#print axioms EMG.Network.Ramanujan.Balanced.renameGraph
#check EMG.Network.Ramanujan.Balanced.lift
#print axioms EMG.Network.Ramanujan.Balanced.lift
#check EMG.Network.Ramanujan.simpleStages
#print axioms EMG.Network.Ramanujan.simpleStages

audit_group_5
#check EMG.Network.Ramanujan.simpleStageOfSupply
#print axioms EMG.Network.Ramanujan.simpleStageOfSupply
#check EMG.Network.Ramanujan.simpleMssOfSupply
#print axioms EMG.Network.Ramanujan.simpleMssOfSupply
#check EMG.Network.Ramanujan.MatchingDeletion.diff_comm
#print axioms EMG.Network.Ramanujan.MatchingDeletion.diff_comm
#check EMG.Network.Ramanujan.MatchingDeletion.diff_transform
#print axioms EMG.Network.Ramanujan.MatchingDeletion.diff_transform
#check EMG.Network.Ramanujan.MatchingDeletion.diff_monomial
#print axioms EMG.Network.Ramanujan.MatchingDeletion.diff_monomial

audit_group_5
#check EMG.Network.Ramanujan.MatchingDeletion.diff_poly
#print axioms EMG.Network.Ramanujan.MatchingDeletion.diff_poly
#check EMG.Network.Ramanujan.MatchingDeletion.eval_poly
#print axioms EMG.Network.Ramanujan.MatchingDeletion.eval_poly
#check EMG.Network.Ramanujan.matching_positive
#print axioms EMG.Network.Ramanujan.matching_positive
#check EMG.Network.Ramanujan.MatchingDeletion.cut_comm
#print axioms EMG.Network.Ramanujan.MatchingDeletion.cut_comm
#check EMG.Network.Ramanujan.MatchingDeletion.pairCut_apply
#print axioms EMG.Network.Ramanujan.MatchingDeletion.pairCut_apply

audit_group_5
#check EMG.Network.Ramanujan.MatchingDeletion.pairCut_comm
#print axioms EMG.Network.Ramanujan.MatchingDeletion.pairCut_comm
#check EMG.Network.Ramanujan.MatchingDeletion.pairCut_step
#print axioms EMG.Network.Ramanujan.MatchingDeletion.pairCut_step
#check EMG.Network.Ramanujan.MatchingDeletion.cost_step
#print axioms EMG.Network.Ramanujan.MatchingDeletion.cost_step
#check EMG.Network.Ramanujan.MatchingDeletion.defect_step
#print axioms EMG.Network.Ramanujan.MatchingDeletion.defect_step
#check EMG.Network.Ramanujan.MatchingDeletion.recurrence
#print axioms EMG.Network.Ramanujan.MatchingDeletion.recurrence

audit_group_5
#check EMG.Network.Ramanujan.MatchingDeletion.total_cons
#print axioms EMG.Network.Ramanujan.MatchingDeletion.total_cons
#check EMG.Network.Ramanujan.MatchingDeletion.degree_le
#print axioms EMG.Network.Ramanujan.MatchingDeletion.degree_le
#check EMG.Network.Ramanujan.MatchingDeletion.degree_lt
#print axioms EMG.Network.Ramanujan.MatchingDeletion.degree_lt
#check EMG.Network.Ramanujan.MatchingDeletion.cost_bound
#print axioms EMG.Network.Ramanujan.MatchingDeletion.cost_bound
#check EMG.Network.Ramanujan.MatchingDeletion.mu_empty
#print axioms EMG.Network.Ramanujan.MatchingDeletion.mu_empty

audit_group_5
#check EMG.Network.Ramanujan.MatchingDeletion.positive_ratio
#print axioms EMG.Network.Ramanujan.MatchingDeletion.positive_ratio
#check EMG.Network.Ramanujan.base_shift
#print axioms EMG.Network.Ramanujan.base_shift
#check EMG.Network.Ramanujan.unitRow_add
#print axioms EMG.Network.Ramanujan.unitRow_add
#check EMG.Network.Ramanujan.base_edge
#print axioms EMG.Network.Ramanujan.base_edge
#check EMG.Network.Ramanujan.det_entry
#print axioms EMG.Network.Ramanujan.det_entry

audit_group_5
#check EMG.Network.Ramanujan.pencil_diff
#print axioms EMG.Network.Ramanujan.pencil_diff
#check EMG.Network.Ramanujan.pencil_affine
#print axioms EMG.Network.Ramanujan.pencil_affine
#check EMG.Network.Ramanujan.pencil_mixed_diff
#print axioms EMG.Network.Ramanujan.pencil_mixed_diff
#check EMG.Network.Ramanujan.det_cross
#print axioms EMG.Network.Ramanujan.det_cross
#check EMG.Network.Ramanujan.pencil_edge
#print axioms EMG.Network.Ramanujan.pencil_edge

audit_group_5
#check EMG.Network.Ramanujan.pencil_mix
#print axioms EMG.Network.Ramanujan.pencil_mix
#check EMG.Network.Ramanujan.bipartite
#print axioms EMG.Network.Ramanujan.bipartite
#check EMG.Network.Ramanujan.mss
#print axioms EMG.Network.Ramanujan.mss
#check EMG.Network.Ramanujan.edge_symm
#print axioms EMG.Network.Ramanujan.edge_symm
#check EMG.Network.Ramanujan.edge_dot
#print axioms EMG.Network.Ramanujan.edge_dot

audit_group_5
#check EMG.Network.Ramanujan.eval_shift_det
#print axioms EMG.Network.Ramanujan.eval_shift_det
#check EMG.Network.Ramanujan.positive_above
#print axioms EMG.Network.Ramanujan.positive_above
#check EMG.Network.Ramanujan.resolventReal
#print axioms EMG.Network.Ramanujan.resolventReal
#check EMG.Network.Ramanujan.resolventPositive
#print axioms EMG.Network.Ramanujan.resolventPositive
#check EMG.Network.Ramanujan.pencil_stable
#print axioms EMG.Network.Ramanujan.pencil_stable

audit_group_5
#check EMG.Network.Ramanujan.pencil_eval
#print axioms EMG.Network.Ramanujan.pencil_eval
#check EMG.Network.Ramanujan.matching_bound
#print axioms EMG.Network.Ramanujan.matching_bound
#check EMG.Network.Ramanujan.heilmannLieb
#print axioms EMG.Network.Ramanujan.heilmannLieb
#check EMG.Network.Ramanujan.nextSign
#print axioms EMG.Network.Ramanujan.nextSign
#check EMG.Network.Ramanujan.selectSigns
#print axioms EMG.Network.Ramanujan.selectSigns

audit_group_5
#check EMG.Network.Ramanujan.edgeSum
#print axioms EMG.Network.Ramanujan.edgeSum
#check EMG.Network.Ramanujan.supply
#print axioms EMG.Network.Ramanujan.supply
#check EMG.NineRays.ref_val
#print axioms EMG.NineRays.ref_val
#check EMG.NineRays.ref_entry
#print axioms EMG.NineRays.ref_entry
#check EMG.NineRays.ref_trace
#print axioms EMG.NineRays.ref_trace

audit_group_5
#check EMG.NineRays.outer_mul
#print axioms EMG.NineRays.outer_mul
#check EMG.NineRays.ref_mem
#print axioms EMG.NineRays.ref_mem
#check EMG.NineRays.trace_apply
#print axioms EMG.NineRays.trace_apply
#check EMG.NineRays.entry_sum
#print axioms EMG.NineRays.entry_sum
#check EMG.NineRays.expansion
#print axioms EMG.NineRays.expansion

audit_group_5
#check EMG.NineRays.parts
#print axioms EMG.NineRays.parts
#check EMG.NineRays.diagonal
#print axioms EMG.NineRays.diagonal
#check EMG.NineRays.coeff_bound
#print axioms EMG.NineRays.coeff_bound
#check EMG.NineRays.unit_coords
#print axioms EMG.NineRays.unit_coords
#check EMG.NineRays.weights_bound
#print axioms EMG.NineRays.weights_bound

audit_group_5
#check EMG.Normal.eventually_kill_span
#print axioms EMG.Normal.eventually_kill_span
#check EMG.Normal.cofiniteTail_strong
#print axioms EMG.Normal.cofiniteTail_strong
#check EMG.Normal.dominated_series_zero
#print axioms EMG.Normal.dominated_series_zero
#check EMG.Normal.test_summable
#print axioms EMG.Normal.test_summable
#check EMG.Normal.zero_normal
#print axioms EMG.Normal.zero_normal

audit_group_5
#check EMG.Normal.series_normal
#print axioms EMG.Normal.series_normal
#check EMG.Normal.vectorForm_normal
#print axioms EMG.Normal.vectorForm_normal
#check EMG.Normal.omitted_vector
#print axioms EMG.Normal.omitted_vector
#check EMG.Normal.contraction_strong_ultraweak
#print axioms EMG.Normal.contraction_strong_ultraweak
#check EMG.Normal.cofiniteTail_ultraweak
#print axioms EMG.Normal.cofiniteTail_ultraweak

audit_group_5
#check EMG.Normal.normal_tail_null
#print axioms EMG.Normal.normal_tail_null
#check EMG.Normal.operator_obstruction
#print axioms EMG.Normal.operator_obstruction
#check EMG.Normal.exact_distances
#print axioms EMG.Normal.exact_distances
#check EMG.OddFit.half_row
#print axioms EMG.OddFit.half_row
#check EMG.OddFit.functional_zero
#print axioms EMG.OddFit.functional_zero

audit_group_5
#check EMG.OddFit.functional_norm
#print axioms EMG.OddFit.functional_norm
#check EMG.OddFit.local_step
#print axioms EMG.OddFit.local_step
#check EMG.OddFit.two_chains
#print axioms EMG.OddFit.two_chains
#check EMG.OddFit.mean_bound
#print axioms EMG.OddFit.mean_bound
#check EMG.OddFit.comparison
#print axioms EMG.OddFit.comparison

audit_group_5
#check EMG.OddFit.total_weight
#print axioms EMG.OddFit.total_weight
#check EMG.OddFit.split_sum
#print axioms EMG.OddFit.split_sum
#check EMG.OddFit.weighted_norm
#print axioms EMG.OddFit.weighted_norm
#check EMG.OddFit.triangle
#print axioms EMG.OddFit.triangle
#check EMG.OddFit.threshold_replacement
#print axioms EMG.OddFit.threshold_replacement

audit_group_5
#check EMG.OddFit.tables_zero
#print axioms EMG.OddFit.tables_zero
#check EMG.OddFit.tables_point
#print axioms EMG.OddFit.tables_point
#check EMG.OddFit.tables_convex
#print axioms EMG.OddFit.tables_convex
#check EMG.OddFit.near_tables
#print axioms EMG.OddFit.near_tables
#check EMG.OddFit.table_upper
#print axioms EMG.OddFit.table_upper

audit_group_5
#check EMG.OddFit.finite_relations
#print axioms EMG.OddFit.finite_relations
#check EMG.OddFit.odd_fit
#print axioms EMG.OddFit.odd_fit
#check EMG.OddFit.threshold_floor
#print axioms EMG.OddFit.threshold_floor
#check EMG.OddFit.threshold_mesh
#print axioms EMG.OddFit.threshold_mesh
#check EMG.OddFit.spectral_mesh
#print axioms EMG.OddFit.spectral_mesh

audit_group_5
#check EMG.OddFit.replace_table
#print axioms EMG.OddFit.replace_table
#check EMG.Operator.image_projection
#print axioms EMG.Operator.image_projection
#check EMG.Operator.projection_unit
#print axioms EMG.Operator.projection_unit
#check EMG.Operator.readout_proj
#print axioms EMG.Operator.readout_proj
#check EMG.Operator.datum
#print axioms EMG.Operator.datum

audit_group_5
#check EMG.quasi_of_growth
#print axioms EMG.quasi_of_growth
#check EMG.ratio_bound
#print axioms EMG.ratio_bound
#check EMG.quasi_least
#print axioms EMG.quasi_least
#check EMG.optimal_comparison
#print axioms EMG.optimal_comparison
#check EMG.family_equivalence
#print axioms EMG.family_equivalence

audit_group_5
#check EMG.OrthogonalRows.angle_range
#print axioms EMG.OrthogonalRows.angle_range
#check EMG.OrthogonalRows.angle_identity
#print axioms EMG.OrthogonalRows.angle_identity
#check EMG.OrthogonalRows.radius_pos
#print axioms EMG.OrthogonalRows.radius_pos
#check EMG.OrthogonalRows.axial_nonneg
#print axioms EMG.OrthogonalRows.axial_nonneg
#check EMG.OrthogonalRows.certify
#print axioms EMG.OrthogonalRows.certify

audit_group_5
#check EMG.OrthogonalRows.complexU
#print axioms EMG.OrthogonalRows.complexU
#check EMG.OrthogonalRows.complexB
#print axioms EMG.OrthogonalRows.complexB
#check EMG.OrthogonalRows.realU
#print axioms EMG.OrthogonalRows.realU
#check EMG.OrthogonalRows.realB
#print axioms EMG.OrthogonalRows.realB
#check EMG.OrthogonalRows.fill
#print axioms EMG.OrthogonalRows.fill

audit_group_5
#check EMG.OrthogonalRows.both_signs
#print axioms EMG.OrthogonalRows.both_signs
#check EMG.OrthogonalRows.mix_gram
#print axioms EMG.OrthogonalRows.mix_gram
#check EMG.OrthogonalRows.mix_free
#print axioms EMG.OrthogonalRows.mix_free
#check EMG.OrthogonalRows.high_anchor
#print axioms EMG.OrthogonalRows.high_anchor
#check EMG.OrthogonalRows.axial_bound
#print axioms EMG.OrthogonalRows.axial_bound

audit_group_5
#check EMG.OrthogonalRows.digit_bound
#print axioms EMG.OrthogonalRows.digit_bound
#check EMG.OrthogonalRows.midpoint
#print axioms EMG.OrthogonalRows.midpoint
#check EMG.OrthogonalRows.two_sign_estimate
#print axioms EMG.OrthogonalRows.two_sign_estimate
#check EMG.OrthogonalRows.normalize
#print axioms EMG.OrthogonalRows.normalize
#check EMG.OrthogonalRows.normalized_lift
#print axioms EMG.OrthogonalRows.normalized_lift

audit_group_5
#check EMG.OrthogonalRows.rectangle_defect
#print axioms EMG.OrthogonalRows.rectangle_defect
#check EMG.OrthogonalRows.rectangle_fit
#print axioms EMG.OrthogonalRows.rectangle_fit
#check EMG.OrthogonalRows.factor_right
#print axioms EMG.OrthogonalRows.factor_right
#check EMG.OrthogonalRows.factor_gram
#print axioms EMG.OrthogonalRows.factor_gram
#check EMG.OrthogonalRows.right_kernel
#print axioms EMG.OrthogonalRows.right_kernel

audit_group_5
#check EMG.OrthogonalRows.completion_of_copies
#print axioms EMG.OrthogonalRows.completion_of_copies
#check EMG.OrthogonalRows.ray_proj
#print axioms EMG.OrthogonalRows.ray_proj
#check EMG.OrthogonalRows.gram_schmidt
#print axioms EMG.OrthogonalRows.gram_schmidt
#check EMG.OrthogonalRows.plane_of_scalar
#print axioms EMG.OrthogonalRows.plane_of_scalar
#check EMG.OrthogonalRows.residual_direction
#print axioms EMG.OrthogonalRows.residual_direction

audit_group_5
#check EMG.OrthogonalRows.meridian
#print axioms EMG.OrthogonalRows.meridian
#check EMG.OrthogonalRows.symmetrize
#print axioms EMG.OrthogonalRows.symmetrize
#check EMG.OrthogonalRows.center_of_charts
#print axioms EMG.OrthogonalRows.center_of_charts
#check EMG.OrthogonalRows.rank_three
#print axioms EMG.OrthogonalRows.rank_three
#check EMG.OrthogonalRows.rank_four
#print axioms EMG.OrthogonalRows.rank_four

audit_group_5
#check EMG.OrthogonalRows.three_value_charge
#print axioms EMG.OrthogonalRows.three_value_charge
#check EMG.OrthogonalRows.real_single
#print axioms EMG.OrthogonalRows.real_single
#check EMG.OrthogonalRows.three_columns
#print axioms EMG.OrthogonalRows.three_columns
#check EMG.OrthogonalRows.complexU_costs
#print axioms EMG.OrthogonalRows.complexU_costs
#check EMG.OrthogonalRows.complexB_costs
#print axioms EMG.OrthogonalRows.complexB_costs

audit_group_5
#check EMG.OrthogonalRows.realU_costs
#print axioms EMG.OrthogonalRows.realU_costs
#check EMG.OrthogonalRows.realB_costs
#print axioms EMG.OrthogonalRows.realB_costs
#check EMG.reassemble
#print axioms EMG.reassemble
#check EMG.net_fit
#print axioms EMG.net_fit
#check EMG.pull_data
#print axioms EMG.pull_data

audit_group_5
#check EMG.single_pair
#print axioms EMG.single_pair
#check EMG.pair_modulus
#print axioms EMG.pair_modulus
#check EMG.Panel.amounts
#print axioms EMG.Panel.amounts
#check EMG.Panel.global_fit
#print axioms EMG.Panel.global_fit
#check EMG.Panel.theorem_of_bands
#print axioms EMG.Panel.theorem_of_bands

audit_group_5
#check EMG.Panel.complex_unrestricted
#print axioms EMG.Panel.complex_unrestricted
#check EMG.Panel.complex_local_borel
#print axioms EMG.Panel.complex_local_borel
#check EMG.Panel.real_unrestricted
#print axioms EMG.Panel.real_unrestricted
#check EMG.Panel.real_local_borel
#print axioms EMG.Panel.real_local_borel
#check EMG.Panel.front
#print axioms EMG.Panel.front

audit_group_5
#check EMG.Panel.back
#print axioms EMG.Panel.back
#check EMG.Panel.mass_pos
#print axioms EMG.Panel.mass_pos
#check EMG.Panel.unit_pos
#print axioms EMG.Panel.unit_pos
#check EMG.Panel.start
#print axioms EMG.Panel.start
#check EMG.Panel.finish
#print axioms EMG.Panel.finish

audit_group_5
#check EMG.Panel.expected
#print axioms EMG.Panel.expected
#check EMG.Panel.finite
#print axioms EMG.Panel.finite
#check EMG.Panel.rounding
#print axioms EMG.Panel.rounding
#check EMG.Panel.from_rectangles
#print axioms EMG.Panel.from_rectangles
#check EMG.Panel.pooled
#print axioms EMG.Panel.pooled

audit_group_5
#check EMG.Panel.step_table
#print axioms EMG.Panel.step_table
#check EMG.Panel.mean_stage
#print axioms EMG.Panel.mean_stage
#check EMG.Panel.decay
#print axioms EMG.Panel.decay
#check EMG.Panel.jordan
#print axioms EMG.Panel.jordan
#check EMG.Panel.jordan_unrestricted
#print axioms EMG.Panel.jordan_unrestricted

audit_group_5
#check EMG.Panel.jordan_local_borel
#print axioms EMG.Panel.jordan_local_borel
#check EMG.Panel.compare
#print axioms EMG.Panel.compare
#check EMG.Panel.three_fit
#print axioms EMG.Panel.three_fit
#check EMG.Panel.four_fit
#print axioms EMG.Panel.four_fit
#check EMG.Panel.column
#print axioms EMG.Panel.column

audit_group_5
#check EMG.Panel.infinite
#print axioms EMG.Panel.infinite
#check EMG.Panel.Trial.error
#print axioms EMG.Panel.Trial.error
#check EMG.Panel.path
#print axioms EMG.Panel.path
#check EMG.Panel.flexible
#print axioms EMG.Panel.flexible
#check EMG.Panel.unit_product
#print axioms EMG.Panel.unit_product

audit_group_5
#check EMG.Panel.recursion
#print axioms EMG.Panel.recursion
#check EMG.Peeling.Row.valid_walk
#print axioms EMG.Peeling.Row.valid_walk
#check EMG.Peeling.Row.unchanged
#print axioms EMG.Peeling.Row.unchanged
#check EMG.Peeling.Row.telescope
#print axioms EMG.Peeling.Row.telescope
#check EMG.Peeling.Row.estimate
#print axioms EMG.Peeling.Row.estimate

audit_group_5
#check EMG.Peeling.Grid.fit
#print axioms EMG.Peeling.Grid.fit
#check EMG.Peeling.glue
#print axioms EMG.Peeling.glue
#check EMG.Peeling.pull_fit
#print axioms EMG.Peeling.pull_fit
#check EMG.Peeling.construct
#print axioms EMG.Peeling.construct
#check EMG.Peeling.five_six
#print axioms EMG.Peeling.five_six

audit_group_5
#check EMG.Peeling.three_four
#print axioms EMG.Peeling.three_four
#check EMG.Peeling.Grid.shift_mean
#print axioms EMG.Peeling.Grid.shift_mean
#check EMG.Peeling.Grid.shift_value
#print axioms EMG.Peeling.Grid.shift_value
#check EMG.Peeling.make_stage
#print axioms EMG.Peeling.make_stage
#check EMG.Peeling.direction_fit
#print axioms EMG.Peeling.direction_fit

audit_group_5
#check EMG.Peeling.complex_directions
#print axioms EMG.Peeling.complex_directions
#check EMG.Peeling.low_position
#print axioms EMG.Peeling.low_position
#check EMG.Peeling.band_fit
#print axioms EMG.Peeling.band_fit
#check EMG.Peeling.low
#print axioms EMG.Peeling.low
#check EMG.Peeling.middle
#print axioms EMG.Peeling.middle

audit_group_5
#check EMG.Peeling.transfer
#print axioms EMG.Peeling.transfer
#check EMG.Peeling.half_difference
#print axioms EMG.Peeling.half_difference
#check EMG.Peeling.directions
#print axioms EMG.Peeling.directions
#check EMG.Peeling.mixed_error
#print axioms EMG.Peeling.mixed_error
#check EMG.Peeling.fixed_entry
#print axioms EMG.Peeling.fixed_entry

audit_group_5
#check EMG.Peeling.fixed_family
#print axioms EMG.Peeling.fixed_family
#check EMG.Peeling.even_price
#print axioms EMG.Peeling.even_price
#check EMG.Peeling.odd_data
#print axioms EMG.Peeling.odd_data
#check EMG.Peeling.middle_position
#print axioms EMG.Peeling.middle_position
#check EMG.Peeling.Grid.push_mean
#print axioms EMG.Peeling.Grid.push_mean

audit_group_5
#check EMG.Peeling.diagonal_fit
#print axioms EMG.Peeling.diagonal_fit
#check EMG.Peeling.middle_even
#print axioms EMG.Peeling.middle_even
#check EMG.Peeling.in_reverse
#print axioms EMG.Peeling.in_reverse
#check EMG.Peeling.in_flip
#print axioms EMG.Peeling.in_flip
#check EMG.Peeling.opposite_flip
#print axioms EMG.Peeling.opposite_flip

audit_group_5
#check EMG.Peeling.walk_eq
#print axioms EMG.Peeling.walk_eq
#check EMG.Peeling.left_disjoint
#print axioms EMG.Peeling.left_disjoint
#check EMG.Peeling.entry_fixed
#print axioms EMG.Peeling.entry_fixed
#check EMG.Peeling.row_estimate
#print axioms EMG.Peeling.row_estimate
#check EMG.Penalty.base_value
#print axioms EMG.Penalty.base_value

audit_group_5
#check EMG.Penalty.select
#print axioms EMG.Penalty.select
#check EMG.Penalty.insert
#print axioms EMG.Penalty.insert
#check EMG.Penalty.variation
#print axioms EMG.Penalty.variation
#check EMG.Penalty.positive_part
#print axioms EMG.Penalty.positive_part
#check EMG.Penalty.total_mass
#print axioms EMG.Penalty.total_mass

audit_group_5
#check EMG.Penalty.deletion
#print axioms EMG.Penalty.deletion
#check EMG.Penalty.complement
#print axioms EMG.Penalty.complement
#check EMG.Penalty.reflected
#print axioms EMG.Penalty.reflected
#check EMG.Penalty.central
#print axioms EMG.Penalty.central
#check EMG.Penalty.average
#print axioms EMG.Penalty.average

audit_group_5
#check EMG.Penalty.potential
#print axioms EMG.Penalty.potential
#check EMG.Cascade.range_rate
#print axioms EMG.Cascade.range_rate
#check EMG.Cascade.seven_factor
#print axioms EMG.Cascade.seven_factor
#check EMG.Cascade.joint_factor
#print axioms EMG.Cascade.joint_factor
#check EMG.Cascade.pure_factor
#print axioms EMG.Cascade.pure_factor

audit_group_5
#check EMG.Cascade.discount
#print axioms EMG.Cascade.discount
#check EMG.Cascade.shape_start
#print axioms EMG.Cascade.shape_start
#check EMG.Cascade.shape_end
#print axioms EMG.Cascade.shape_end
#check EMG.Cascade.average
#print axioms EMG.Cascade.average
#check EMG.Realize.route_odd_ge_one
#print axioms EMG.Realize.route_odd_ge_one

audit_group_5
#check EMG.Realize.pair_of_fit
#print axioms EMG.Realize.pair_of_fit
#check EMG.Realize.even_of_fit
#print axioms EMG.Realize.even_of_fit
#check EMG.Realize.readout_additive
#print axioms EMG.Realize.readout_additive
#check EMG.Realize.projectionFit_readout
#print axioms EMG.Realize.projectionFit_readout
#check EMG.Realize.matrix_even_of_fit
#print axioms EMG.Realize.matrix_even_of_fit

audit_group_5
#check EMG.Realize.block_inside
#print axioms EMG.Realize.block_inside
#check EMG.Realize.block_other
#print axioms EMG.Realize.block_other
#check EMG.Realize.block_recover
#print axioms EMG.Realize.block_recover
#check EMG.Realize.split_absorb
#print axioms EMG.Realize.split_absorb
#check EMG.Realize.flip_supported
#print axioms EMG.Realize.flip_supported

audit_group_5
#check EMG.Realize.blockMean_apply
#print axioms EMG.Realize.blockMean_apply
#check EMG.Realize.blockMean_pair
#print axioms EMG.Realize.blockMean_pair
#check EMG.Realize.blockMean_supported
#print axioms EMG.Realize.blockMean_supported
#check EMG.Realize.blockMean_commutes
#print axioms EMG.Realize.blockMean_commutes
#check EMG.Realize.blockOdd_bound
#print axioms EMG.Realize.blockOdd_bound

audit_group_5
#check EMG.Realize.blockGrid_exists
#print axioms EMG.Realize.blockGrid_exists
#check EMG.Realize.projectionFit_of_fits
#print axioms EMG.Realize.projectionFit_of_fits
#check EMG.Realize.even_of_matrix_fits
#print axioms EMG.Realize.even_of_matrix_fits
#check EMG.Realize.matrix_inputs_of_fit
#print axioms EMG.Realize.matrix_inputs_of_fit
#check EMG.Realize.blockMean_star
#print axioms EMG.Realize.blockMean_star

audit_group_5
#check EMG.Realize.block_level
#print axioms EMG.Realize.block_level
#check EMG.Realize.blockGrid_mean
#print axioms EMG.Realize.blockGrid_mean
#check EMG.Realize.blockGrid_value
#print axioms EMG.Realize.blockGrid_value
#check EMG.Realize.ProjectionFit.nonneg
#print axioms EMG.Realize.ProjectionFit.nonneg
#check EMG.Realize.blockGrid_bounds
#print axioms EMG.Realize.blockGrid_bounds

audit_group_5
#check EMG.Realize.calc_commutes
#print axioms EMG.Realize.calc_commutes
#check EMG.Realize.calc_supported
#print axioms EMG.Realize.calc_supported
#check EMG.FinitePlane.coefficient_bound
#print axioms EMG.FinitePlane.coefficient_bound
#check EMG.FinitePlane.truncation
#print axioms EMG.FinitePlane.truncation
#check EMG.FinitePlane.coefficient_mass
#print axioms EMG.FinitePlane.coefficient_mass

audit_group_5
#check EMG.FinitePlane.size
#print axioms EMG.FinitePlane.size
#check EMG.Realize.route_margin
#print axioms EMG.Realize.route_margin
#check EMG.Realize.scale_inputs
#print axioms EMG.Realize.scale_inputs
#check EMG.Realize.compatible_of_fit
#print axioms EMG.Realize.compatible_of_fit
#check EMG.Realize.cuts_unrestricted
#print axioms EMG.Realize.cuts_unrestricted

audit_group_5
#check EMG.Realize.cuts_local_borel
#print axioms EMG.Realize.cuts_local_borel
#check EMG.FinitePlane.rotate_ray
#print axioms EMG.FinitePlane.rotate_ray
#check EMG.FinitePlane.ray_fit
#print axioms EMG.FinitePlane.ray_fit
#check EMG.FinitePlane.extension
#print axioms EMG.FinitePlane.extension
#check EMG.FinitePlane.expand_step
#print axioms EMG.FinitePlane.expand_step

audit_group_5
#check EMG.FinitePlane.even_neg
#print axioms EMG.FinitePlane.even_neg
#check EMG.FinitePlane.even_fit
#print axioms EMG.FinitePlane.even_fit
#check EMG.FinitePlane.gluing
#print axioms EMG.FinitePlane.gluing
#check EMG.FinitePlane.sym_swap
#print axioms EMG.FinitePlane.sym_swap
#check EMG.FinitePlane.sym_self
#print axioms EMG.FinitePlane.sym_self

audit_group_5
#check EMG.FinitePlane.sym_combine
#print axioms EMG.FinitePlane.sym_combine
#check EMG.FinitePlane.sym_diff
#print axioms EMG.FinitePlane.sym_diff
#check EMG.FinitePlane.polar_close
#print axioms EMG.FinitePlane.polar_close
#check EMG.FinitePlane.local_step
#print axioms EMG.FinitePlane.local_step
#check EMG.FinitePlane.diagonal_error
#print axioms EMG.FinitePlane.diagonal_error

audit_group_5
#check EMG.FinitePlane.chart_unrestricted
#print axioms EMG.FinitePlane.chart_unrestricted
#check EMG.FinitePlane.chart_borel
#print axioms EMG.FinitePlane.chart_borel
#check EMG.FinitePlane.unrestricted
#print axioms EMG.FinitePlane.unrestricted
#check EMG.FinitePlane.local_borel
#print axioms EMG.FinitePlane.local_borel
#check EMG.FinitePlane.exact_extension
#print axioms EMG.FinitePlane.exact_extension

audit_group_5
#check EMG.FinitePlane.polar_smul
#print axioms EMG.FinitePlane.polar_smul
#check EMG.FinitePlane.polar_transfer
#print axioms EMG.FinitePlane.polar_transfer
#check EMG.FinitePlane.polar_sum
#print axioms EMG.FinitePlane.polar_sum
#check EMG.FinitePlane.polarColumn_ray
#print axioms EMG.FinitePlane.polarColumn_ray
#check EMG.FinitePlane.polarFunctional_ray
#print axioms EMG.FinitePlane.polarFunctional_ray

audit_group_5
#check EMG.FinitePlane.represent
#print axioms EMG.FinitePlane.represent
#check EMG.Poles.perm
#print axioms EMG.Poles.perm
#check EMG.Poles.normal
#print axioms EMG.Poles.normal
#check EMG.Poles.meridian
#print axioms EMG.Poles.meridian
#check EMG.Poles.rotate
#print axioms EMG.Poles.rotate

audit_group_5
#check EMG.Poles.prescribed
#print axioms EMG.Poles.prescribed
#check EMG.Poles.bottom
#print axioms EMG.Poles.bottom
#check EMG.Poles.tangent_sum
#print axioms EMG.Poles.tangent_sum
#check EMG.Poles.tangent
#print axioms EMG.Poles.tangent
#check EMG.Poles.advance
#print axioms EMG.Poles.advance

audit_group_5
#check EMG.Poles.drift
#print axioms EMG.Poles.drift
#check EMG.Poles.adjust
#print axioms EMG.Poles.adjust
#check EMG.Poles.walk
#print axioms EMG.Poles.walk
#check EMG.Poles.compare
#print axioms EMG.Poles.compare
#check EMG.Poles.polar_cap
#print axioms EMG.Poles.polar_cap

audit_group_5
#check EMG.Poles.cap
#print axioms EMG.Poles.cap
#check EMG.Poles.cap_inside
#print axioms EMG.Poles.cap_inside
#check EMG.Poles.pivot
#print axioms EMG.Poles.pivot
#check EMG.Poles.transfer
#print axioms EMG.Poles.transfer
#check EMG.Poles.smooth
#print axioms EMG.Poles.smooth

audit_group_5
#check EMG.Pooled.join_empty_left
#print axioms EMG.Pooled.join_empty_left
#check EMG.Pooled.join_empty_right
#print axioms EMG.Pooled.join_empty_right
#check EMG.Pooled.SumsInto.padded_sum
#print axioms EMG.Pooled.SumsInto.padded_sum
#check EMG.Pooled.Shared.of_sums
#print axioms EMG.Pooled.Shared.of_sums
#check EMG.Pooled.Window.band_mono
#print axioms EMG.Pooled.Window.band_mono

audit_group_5
#check EMG.Pooled.Window.ClosedSums.sumsInto
#print axioms EMG.Pooled.Window.ClosedSums.sumsInto
#check EMG.Pooled.Window.Estimate.canFit
#print axioms EMG.Pooled.Window.Estimate.canFit
#check EMG.Pooled.Window.shared
#print axioms EMG.Pooled.Window.shared
#check EMG.Pooled.empty_best
#print axioms EMG.Pooled.empty_best
#check EMG.Pooled.CanFit.of_fit
#print axioms EMG.Pooled.CanFit.of_fit

audit_group_5
#check EMG.Pooled.canFit_iff
#print axioms EMG.Pooled.canFit_iff
#check EMG.Pooled.empty_mem
#print axioms EMG.Pooled.empty_mem
#check EMG.Pooled.cost_le
#print axioms EMG.Pooled.cost_le
#check EMG.Pooled.cost_approach
#print axioms EMG.Pooled.cost_approach
#check EMG.Pooled.best_le_cost
#print axioms EMG.Pooled.best_le_cost

audit_group_5
#check EMG.Pooled.cost_empty
#print axioms EMG.Pooled.cost_empty
#check EMG.Pooled.Shared.individual
#print axioms EMG.Pooled.Shared.individual
#check EMG.Pooled.Shared.pair
#print axioms EMG.Pooled.Shared.pair
#check EMG.Pooled.Shared.three
#print axioms EMG.Pooled.Shared.three
#check EMG.Pooled.Shared.bounds
#print axioms EMG.Pooled.Shared.bounds

audit_group_5
#check EMG.Pooled.budget
#print axioms EMG.Pooled.budget
#check EMG.Pooled.weighted
#print axioms EMG.Pooled.weighted
#check EMG.Pooled.Window.loss_eq
#print axioms EMG.Pooled.Window.loss_eq
#check EMG.Pooled.Window.best_eq
#print axioms EMG.Pooled.Window.best_eq
#check EMG.Pooled.Window.cost_eq
#print axioms EMG.Pooled.Window.cost_eq

audit_group_5
#check EMG.Pooled.Window.CornerEstimate.extend
#print axioms EMG.Pooled.Window.CornerEstimate.extend
#check EMG.Pooled.Window.corner_budget
#print axioms EMG.Pooled.Window.corner_budget
#check EMG.Pooled.reflect_twice
#print axioms EMG.Pooled.reflect_twice
#check EMG.Pooled.switch_reflect
#print axioms EMG.Pooled.switch_reflect
#check EMG.Pooled.reflect_coordinate
#print axioms EMG.Pooled.reflect_coordinate

audit_group_5
#check EMG.Pooled.Window.coordinate_norm
#print axioms EMG.Pooled.Window.coordinate_norm
#check EMG.Pooled.support_right
#print axioms EMG.Pooled.support_right
#check EMG.Pooled.separate
#print axioms EMG.Pooled.separate
#check EMG.Pooled.switch_inside
#print axioms EMG.Pooled.switch_inside
#check EMG.Pooled.turn_restrict
#print axioms EMG.Pooled.turn_restrict

audit_group_5
#check EMG.Pooled.switch_sum
#print axioms EMG.Pooled.switch_sum
#check EMG.Pooled.Window.sample_inside
#print axioms EMG.Pooled.Window.sample_inside
#check EMG.Pooled.Window.Sum.samples
#print axioms EMG.Pooled.Window.Sum.samples
#check EMG.Pooled.Window.Sum.coordinates
#print axioms EMG.Pooled.Window.Sum.coordinates
#check EMG.Pooled.Window.Sum.join
#print axioms EMG.Pooled.Window.Sum.join

audit_group_5
#check EMG.Pooled.oddPart_flip
#print axioms EMG.Pooled.oddPart_flip
#check EMG.Pooled.oddPart_split
#print axioms EMG.Pooled.oddPart_split
#check EMG.Pooled.Rectangle.residual_flip
#print axioms EMG.Pooled.Rectangle.residual_flip
#check EMG.Pooled.Rectangle.orient
#print axioms EMG.Pooled.Rectangle.orient
#check EMG.Pooled.Rectangle.residuals_bounded
#print axioms EMG.Pooled.Rectangle.residuals_bounded

audit_group_5
#check EMG.Pooled.Rectangle.residual_le_loss
#print axioms EMG.Pooled.Rectangle.residual_le_loss
#check EMG.Pooled.Rectangle.loss_nonneg
#print axioms EMG.Pooled.Rectangle.loss_nonneg
#check EMG.Pooled.Rectangle.loss_le
#print axioms EMG.Pooled.Rectangle.loss_le
#check EMG.Pooled.Rectangle.approach
#print axioms EMG.Pooled.Rectangle.approach
#check EMG.Pooled.Rectangle.best_nonneg
#print axioms EMG.Pooled.Rectangle.best_nonneg

audit_group_5
#check EMG.Pooled.Rectangle.best_le_loss
#print axioms EMG.Pooled.Rectangle.best_le_loss
#check EMG.Pooled.Rectangle.best_le
#print axioms EMG.Pooled.Rectangle.best_le
#check EMG.Pooled.Rectangle.le_best
#print axioms EMG.Pooled.Rectangle.le_best
#check EMG.Pooled.Rectangle.near_best
#print axioms EMG.Pooled.Rectangle.near_best
#check EMG.Pooled.Join.residual_split
#print axioms EMG.Pooled.Join.residual_split

audit_group_5
#check EMG.Pooled.Join.loss_pair
#print axioms EMG.Pooled.Join.loss_pair
#check EMG.Pooled.Join.residual_three
#print axioms EMG.Pooled.Join.residual_three
#check EMG.Pooled.Join.loss_three
#print axioms EMG.Pooled.Join.loss_three
#check EMG.Pooled.Join.best_pair
#print axioms EMG.Pooled.Join.best_pair
#check EMG.Pooled.Join.best_three
#print axioms EMG.Pooled.Join.best_three

audit_group_5
#check EMG.Potentials.sign_test
#print axioms EMG.Potentials.sign_test
#check EMG.Potentials.positive_root
#print axioms EMG.Potentials.positive_root
#check EMG.Potentials.root_block
#print axioms EMG.Potentials.root_block
#check EMG.Potentials.root_blocks
#print axioms EMG.Potentials.root_blocks
#check EMG.Potentials.pinch_average
#print axioms EMG.Potentials.pinch_average

audit_group_5
#check EMG.Potentials.root_cross
#print axioms EMG.Potentials.root_cross
#check EMG.Potentials.signed_mass
#print axioms EMG.Potentials.signed_mass
#check EMG.Potentials.signed_root
#print axioms EMG.Potentials.signed_root
#check EMG.Potentials.cost_bdd
#print axioms EMG.Potentials.cost_bdd
#check EMG.Potentials.radius_le
#print axioms EMG.Potentials.radius_le

audit_group_5
#check EMG.Potentials.gap_finite
#print axioms EMG.Potentials.gap_finite
#check EMG.Potentials.gap_hilbert
#print axioms EMG.Potentials.gap_hilbert
#check EMG.Potentials.descent_curve
#print axioms EMG.Potentials.descent_curve
#check EMG.Potentials.block_of_sign
#print axioms EMG.Potentials.block_of_sign
#check EMG.Potentials.block_estimate
#print axioms EMG.Potentials.block_estimate

audit_group_5
#check EMG.Potentials.cut_estimate
#print axioms EMG.Potentials.cut_estimate
#check EMG.Potentials.calculus_of_cuts
#print axioms EMG.Potentials.calculus_of_cuts
#check EMG.Potentials.residual_modulus
#print axioms EMG.Potentials.residual_modulus
#check EMG.Potentials.energy_descent
#print axioms EMG.Potentials.energy_descent
#check EMG.Potentials.normalized_direction
#print axioms EMG.Potentials.normalized_direction

audit_group_5
#check EMG.Potentials.energy_bdd
#print axioms EMG.Potentials.energy_bdd
#check EMG.Potentials.cubic_drop
#print axioms EMG.Potentials.cubic_drop
#check EMG.Potentials.residual_gap
#print axioms EMG.Potentials.residual_gap
#check EMG.Potentials.near_stationary
#print axioms EMG.Potentials.near_stationary
#check EMG.Potentials.minimizing_residual
#print axioms EMG.Potentials.minimizing_residual

audit_group_5
#check EMG.Potentials.finite_poincare
#print axioms EMG.Potentials.finite_poincare
#check EMG.Potentials.radius_transport
#print axioms EMG.Potentials.radius_transport
#check EMG.Potentials.variation_contract
#print axioms EMG.Potentials.variation_contract
#check EMG.Potentials.corner_limit
#print axioms EMG.Potentials.corner_limit
#check EMG.Potentials.dense_transfer
#print axioms EMG.Potentials.dense_transfer

audit_group_5
#check EMG.Potentials.load_bound
#print axioms EMG.Potentials.load_bound
#check EMG.Potentials.dual_support
#print axioms EMG.Potentials.dual_support
#check EMG.Potentials.ball_support
#print axioms EMG.Potentials.ball_support
#check EMG.Potentials.edge_support
#print axioms EMG.Potentials.edge_support
#check EMG.Potentials.dense_convergence
#print axioms EMG.Potentials.dense_convergence

audit_group_5
#check EMG.Potentials.finite_corners
#print axioms EMG.Potentials.finite_corners
#check EMG.Potentials.radius_lipschitz
#print axioms EMG.Potentials.radius_lipschitz
#check EMG.Potentials.predual_load
#print axioms EMG.Potentials.predual_load
#check EMG.Potentials.divergence_zero
#print axioms EMG.Potentials.divergence_zero
#check EMG.Potentials.divergence_pairing
#print axioms EMG.Potentials.divergence_pairing

audit_group_5
#check EMG.Potentials.divergence_support
#print axioms EMG.Potentials.divergence_support
#check EMG.Potentials.support_comparison
#print axioms EMG.Potentials.support_comparison
#check EMG.Pricing.scaling
#print axioms EMG.Pricing.scaling
#check EMG.Pricing.size_pos
#print axioms EMG.Pricing.size_pos
#check EMG.Pricing.bound
#print axioms EMG.Pricing.bound

audit_group_5
#check EMG.Pricing.separator
#print axioms EMG.Pricing.separator
#check EMG.Pricing.local_separator
#print axioms EMG.Pricing.local_separator
#check EMG.Operator.compact_dual
#print axioms EMG.Operator.compact_dual
#check EMG.Operator.restrict_datum
#print axioms EMG.Operator.restrict_datum
#check EMG.Operator.qg_uniform
#print axioms EMG.Operator.qg_uniform

audit_group_5
#check EMG.Operator.lift_of_reductions
#print axioms EMG.Operator.lift_of_reductions
#check EMG.Operator.uniform_iff_linear
#print axioms EMG.Operator.uniform_iff_linear
#check EMG.Operator.all_pairs
#print axioms EMG.Operator.all_pairs
#check EMG.Operator.quotient_iff
#print axioms EMG.Operator.quotient_iff
#check EMG.Operator.norm_closure
#print axioms EMG.Operator.norm_closure

audit_group_5
#check EMG.Operator.centered_borel
#print axioms EMG.Operator.centered_borel
#check EMG.Projective.lift_pt
#print axioms EMG.Projective.lift_pt
#check EMG.Projective.realize_motion
#print axioms EMG.Projective.realize_motion
#check EMG.Projective.real_form
#print axioms EMG.Projective.real_form
#check EMG.Projective.incidence
#print axioms EMG.Projective.incidence

audit_group_5
#check EMG.Projective.in_range
#print axioms EMG.Projective.in_range
#check EMG.Projective.move_pair
#print axioms EMG.Projective.move_pair
#check EMG.Projective.axes
#print axioms EMG.Projective.axes
#check EMG.Projective.coordinates
#print axioms EMG.Projective.coordinates
#check EMG.growth_comp
#print axioms EMG.growth_comp

audit_group_5
#check EMG.homog_comp
#print axioms EMG.homog_comp
#check EMG.copies_bound
#print axioms EMG.copies_bound
#check EMG.fixed_columns
#print axioms EMG.fixed_columns
#check EMG.proper_images
#print axioms EMG.proper_images
#check EMG.proper_lift
#print axioms EMG.proper_lift

audit_group_5
#check EMG.Quotient.supNorm_le
#print axioms EMG.Quotient.supNorm_le
#check EMG.Quotient.le_supNorm
#print axioms EMG.Quotient.le_supNorm
#check EMG.Quotient.bounded_sub
#print axioms EMG.Quotient.bounded_sub
#check EMG.Quotient.defect_le
#print axioms EMG.Quotient.defect_le
#check EMG.Quotient.defect_bound
#print axioms EMG.Quotient.defect_bound

audit_group_5
#check EMG.Quotient.zero_error
#print axioms EMG.Quotient.zero_error
#check EMG.Quotient.error_nonneg
#print axioms EMG.Quotient.error_nonneg
#check EMG.Quotient.costs_nonempty
#print axioms EMG.Quotient.costs_nonempty
#check EMG.Quotient.costs_below
#print axioms EMG.Quotient.costs_below
#check EMG.Quotient.approx
#print axioms EMG.Quotient.approx

audit_group_5
#check EMG.Quotient.dist_le
#print axioms EMG.Quotient.dist_le
#check EMG.Quotient.le_dist
#print axioms EMG.Quotient.le_dist
#check EMG.Quotient.pull_bounded
#print axioms EMG.Quotient.pull_bounded
#check EMG.Quotient.pull_norm
#print axioms EMG.Quotient.pull_norm
#check EMG.Quotient.pull_defect_iff
#print axioms EMG.Quotient.pull_defect_iff

audit_group_5
#check EMG.Quotient.pull_defect
#print axioms EMG.Quotient.pull_defect
#check EMG.Quotient.close_limit
#print axioms EMG.Quotient.close_limit
#check EMG.Quotient.tail_fit
#print axioms EMG.Quotient.tail_fit
#check EMG.Quotient.descend_fit
#print axioms EMG.Quotient.descend_fit
#check EMG.Quotient.pull_distance
#print axioms EMG.Quotient.pull_distance

audit_group_5
#check EMG.Quotient.pull_normal
#print axioms EMG.Quotient.pull_normal
#check EMG.Quotient.pullback
#print axioms EMG.Quotient.pullback
#check EMG.Quotient.finite_le_distance
#print axioms EMG.Quotient.finite_le_distance
#check EMG.Quotient.small_scale
#print axioms EMG.Quotient.small_scale
#check EMG.Quotient.residual_defect
#print axioms EMG.Quotient.residual_defect

audit_group_5
#check EMG.Quotient.split_error
#print axioms EMG.Quotient.split_error
#check EMG.Quotient.residual_modulus
#print axioms EMG.Quotient.residual_modulus
#check EMG.Quotient.fiber_estimate
#print axioms EMG.Quotient.fiber_estimate
#check EMG.Quotient.fiber_bounds
#print axioms EMG.Quotient.fiber_bounds
#check EMG.Quotient.midpoint_near
#print axioms EMG.Quotient.midpoint_near

audit_group_5
#check EMG.Quotient.bounded_down
#print axioms EMG.Quotient.bounded_down
#check EMG.Quotient.perturb_defect
#print axioms EMG.Quotient.perturb_defect
#check EMG.Quotient.dist_shift_le
#print axioms EMG.Quotient.dist_shift_le
#check EMG.Quotient.distance_perturb
#print axioms EMG.Quotient.distance_perturb
#check EMG.Quotient.midpoint_descent
#print axioms EMG.Quotient.midpoint_descent

audit_group_5
#check EMG.Quotient.reset_zero
#print axioms EMG.Quotient.reset_zero
#check EMG.Quotient.reset_bounded
#print axioms EMG.Quotient.reset_bounded
#check EMG.Quotient.reset_defect
#print axioms EMG.Quotient.reset_defect
#check EMG.Quotient.restore_distance
#print axioms EMG.Quotient.restore_distance
#check EMG.Quotient.uniform_unnormalized
#print axioms EMG.Quotient.uniform_unnormalized

audit_group_5
#check EMG.Quotient.uniform_restrict
#print axioms EMG.Quotient.uniform_restrict
#check EMG.Quotient.quantitative_descent
#print axioms EMG.Quotient.quantitative_descent
#check EMG.Quotient.pointwise_bound
#print axioms EMG.Quotient.pointwise_bound
#check EMG.Quotient.uniform_combine
#print axioms EMG.Quotient.uniform_combine
#check EMG.Quotient.uniform_mono
#print axioms EMG.Quotient.uniform_mono

audit_group_5
#check EMG.Quotient.uniform_iff
#print axioms EMG.Quotient.uniform_iff
#check EMG.Quotient.distance_eq_inf_sup
#print axioms EMG.Quotient.distance_eq_inf_sup
#check EMG.Quotient.exact_descent
#print axioms EMG.Quotient.exact_descent
#check EMG.Quotient.closed_test
#print axioms EMG.Quotient.closed_test
#check EMG.Quotient.finite_batch_fit
#print axioms EMG.Quotient.finite_batch_fit

audit_group_5
#check EMG.Quotient.attain_distance
#print axioms EMG.Quotient.attain_distance
#check EMG.Quotient.attained_down
#print axioms EMG.Quotient.attained_down
#check EMG.Quotient.exact_of_uniform
#print axioms EMG.Quotient.exact_of_uniform
#check EMG.Quotient.corner_fit
#print axioms EMG.Quotient.corner_fit
#check EMG.Quotient.finite_of_unbounded_corners
#print axioms EMG.Quotient.finite_of_unbounded_corners

audit_group_5
#check EMG.Radial.reproduce
#print axioms EMG.Radial.reproduce
#check EMG.Radial.borel_estimate
#print axioms EMG.Radial.borel_estimate
#check EMG.Radial.unrestricted_estimate
#print axioms EMG.Radial.unrestricted_estimate
#check EMG.Radial.comparisons
#print axioms EMG.Radial.comparisons
#check EMG.Radial.residual_fit
#print axioms EMG.Radial.residual_fit

audit_group_5
#check EMG.FinitePlane.columnProjection_empty
#print axioms EMG.FinitePlane.columnProjection_empty
#check EMG.FinitePlane.columnProjection_insert
#print axioms EMG.FinitePlane.columnProjection_insert
#check EMG.FinitePlane.columnProjection_orthogonal
#print axioms EMG.FinitePlane.columnProjection_orthogonal
#check EMG.FinitePlane.columnProjection_ray
#print axioms EMG.FinitePlane.columnProjection_ray
#check EMG.FinitePlane.projection_coordinates
#print axioms EMG.FinitePlane.projection_coordinates

audit_group_5
#check EMG.FinitePlane.column_bound
#print axioms EMG.FinitePlane.column_bound
#check EMG.FinitePlane.rank_bound
#print axioms EMG.FinitePlane.rank_bound
#check EMG.FinitePlane.coordinate_variation
#print axioms EMG.FinitePlane.coordinate_variation
#check EMG.FinitePlane.coordinate_estimate
#print axioms EMG.FinitePlane.coordinate_estimate
#check EMG.FinitePlane.projection_norm_bound
#print axioms EMG.FinitePlane.projection_norm_bound

audit_group_5
#check EMG.FinitePlane.norm_bound
#print axioms EMG.FinitePlane.norm_bound
#check EMG.RayField.profile_common
#print axioms EMG.RayField.profile_common
#check EMG.RayField.common_fit
#print axioms EMG.RayField.common_fit
#check EMG.RayField.trace_positive
#print axioms EMG.RayField.trace_positive
#check EMG.RayField.trace_upper
#print axioms EMG.RayField.trace_upper

audit_group_5
#check EMG.RayField.peel
#print axioms EMG.RayField.peel
#check EMG.RayField.trace_lower
#print axioms EMG.RayField.trace_lower
#check EMG.RayField.extend_lines
#print axioms EMG.RayField.extend_lines
#check EMG.RayField.corner_fit
#print axioms EMG.RayField.corner_fit
#check EMG.RayField.orthogonal
#print axioms EMG.RayField.orthogonal

audit_group_5
#check EMG.RayField.pull_borel
#print axioms EMG.RayField.pull_borel
#check EMG.RayField.pull_join
#print axioms EMG.RayField.pull_join
#check EMG.RayField.pull_complement
#print axioms EMG.RayField.pull_complement
#check EMG.RayField.affine
#print axioms EMG.RayField.affine
#check EMG.RayField.reproduce_common
#print axioms EMG.RayField.reproduce_common

audit_group_5
#check EMG.RayField.sum_error
#print axioms EMG.RayField.sum_error
#check EMG.RayField.finite_fit
#print axioms EMG.RayField.finite_fit
#check EMG.RayField.field_fit
#print axioms EMG.RayField.field_fit
#check EMG.RayField.scalar_fit
#print axioms EMG.RayField.scalar_fit
#check EMG.RayField.continuous_extension
#print axioms EMG.RayField.continuous_extension

audit_group_5
#check EMG.RayField.local_fit
#print axioms EMG.RayField.local_fit
#check EMG.RayField.geometry
#print axioms EMG.RayField.geometry
#check EMG.RayField.cycle
#print axioms EMG.RayField.cycle
#check EMG.RayField.normalization
#print axioms EMG.RayField.normalization
#check EMG.RayField.moment_marginals
#print axioms EMG.RayField.moment_marginals

audit_group_5
#check EMG.RayField.centered_data
#print axioms EMG.RayField.centered_data
#check EMG.RayField.local_relation
#print axioms EMG.RayField.local_relation
#check EMG.RayField.unrestricted_relation
#print axioms EMG.RayField.unrestricted_relation
#check EMG.RayField.action_one
#print axioms EMG.RayField.action_one
#check EMG.RayField.quarter_turn
#print axioms EMG.RayField.quarter_turn

audit_group_5
#check EMG.RayField.transport_frame
#print axioms EMG.RayField.transport_frame
#check EMG.RayField.transport_hit
#print axioms EMG.RayField.transport_hit
#check EMG.RayField.residual_distance
#print axioms EMG.RayField.residual_distance
#check EMG.RayField.motion
#print axioms EMG.RayField.motion
#check EMG.RayField.component
#print axioms EMG.RayField.component

audit_group_5
#check EMG.RayField.product_cover
#print axioms EMG.RayField.product_cover
#check EMG.RayField.product_fit
#print axioms EMG.RayField.product_fit
#check EMG.RayField.borel_field
#print axioms EMG.RayField.borel_field
#check EMG.RayField.reflection_unitary
#print axioms EMG.RayField.reflection_unitary
#check EMG.RayField.bracket_bound
#print axioms EMG.RayField.bracket_bound

audit_group_5
#check EMG.RayField.turn_unitary
#print axioms EMG.RayField.turn_unitary
#check EMG.RayField.displacement
#print axioms EMG.RayField.displacement
#check EMG.RayField.imaginary_symmetry
#print axioms EMG.RayField.imaginary_symmetry
#check EMG.RayField.conjugate_ray
#print axioms EMG.RayField.conjugate_ray
#check EMG.RayField.fixed_ray_unique
#print axioms EMG.RayField.fixed_ray_unique

audit_group_5
#check EMG.RayModulus.outer_phase
#print axioms EMG.RayModulus.outer_phase
#check EMG.RayModulus.slice_project
#print axioms EMG.RayModulus.slice_project
#check EMG.RayModulus.slice_frame
#print axioms EMG.RayModulus.slice_frame
#check EMG.RayModulus.slice_distance
#print axioms EMG.RayModulus.slice_distance
#check EMG.RayModulus.through
#print axioms EMG.RayModulus.through

audit_group_5
#check EMG.RayModulus.frame_exists
#print axioms EMG.RayModulus.frame_exists
#check EMG.RayModulus.nonnegative
#print axioms EMG.RayModulus.nonnegative
#check EMG.RayModulus.comparison
#print axioms EMG.RayModulus.comparison
#check EMG.RayModulus.modulus
#print axioms EMG.RayModulus.modulus
#check EMG.RayModulus.centered_frame
#print axioms EMG.RayModulus.centered_frame

audit_group_5
#check EMG.RayModulus.continuous_envelope
#print axioms EMG.RayModulus.continuous_envelope
#check EMG.RayModulus.reduce_to_continuous
#print axioms EMG.RayModulus.reduce_to_continuous
#check EMG.RayModulus.unrestricted
#print axioms EMG.RayModulus.unrestricted
#check EMG.RayModulus.continuous_of_exact
#print axioms EMG.RayModulus.continuous_of_exact
#check EMG.Realize.best_exists
#print axioms EMG.Realize.best_exists

audit_group_5
#check EMG.Realize.corner_best
#print axioms EMG.Realize.corner_best
#check EMG.Realize.center_exists
#print axioms EMG.Realize.center_exists
#check EMG.Realize.common_cut_mesh
#print axioms EMG.Realize.common_cut_mesh
#check EMG.Realize.Coordinates.forward_inverse
#print axioms EMG.Realize.Coordinates.forward_inverse
#check EMG.Realize.Coordinates.compression_norm
#print axioms EMG.Realize.Coordinates.compression_norm

audit_group_5
#check EMG.Realize.hermitian_fixed
#print axioms EMG.Realize.hermitian_fixed
#check EMG.Realize.orth_rev
#print axioms EMG.Realize.orth_rev
#check EMG.Realize.split_other
#print axioms EMG.Realize.split_other
#check EMG.Realize.split_left
#print axioms EMG.Realize.split_left
#check EMG.Realize.split_right
#print axioms EMG.Realize.split_right

audit_group_5
#check EMG.Realize.split_mass
#print axioms EMG.Realize.split_mass
#check EMG.Realize.rank_trace
#print axioms EMG.Realize.rank_trace
#check EMG.Realize.calc_mul
#print axioms EMG.Realize.calc_mul
#check EMG.Realize.split_rank
#print axioms EMG.Realize.split_rank
#check EMG.Realize.orth_sub
#print axioms EMG.Realize.orth_sub

audit_group_5
#check EMG.Realize.rank_mass
#print axioms EMG.Realize.rank_mass
#check EMG.Realize.comparison_pattern
#print axioms EMG.Realize.comparison_pattern
#check EMG.Realize.scalar_digits
#print axioms EMG.Realize.scalar_digits
#check EMG.Realize.width_value
#print axioms EMG.Realize.width_value
#check EMG.Realize.digit_value
#print axioms EMG.Realize.digit_value

audit_group_5
#check EMG.Realize.terminal_digits
#print axioms EMG.Realize.terminal_digits
#check EMG.Realize.terminal_estimate
#print axioms EMG.Realize.terminal_estimate
#check EMG.Realize.flip_mul
#print axioms EMG.Realize.flip_mul
#check EMG.Realize.flip_inside
#print axioms EMG.Realize.flip_inside
#check EMG.Realize.exchange_of_cuts
#print axioms EMG.Realize.exchange_of_cuts

audit_group_5
#check EMG.Realize.matrix_add
#print axioms EMG.Realize.matrix_add
#check EMG.Realize.matrix_realization
#print axioms EMG.Realize.matrix_realization
#check EMG.Realize.matrix_estimate
#print axioms EMG.Realize.matrix_estimate
#check EMG.Realize.opposite_val
#print axioms EMG.Realize.opposite_val
#check EMG.Realize.pinch_pair
#print axioms EMG.Realize.pinch_pair

audit_group_5
#check EMG.Realize.pinch_map
#print axioms EMG.Realize.pinch_map
#check EMG.Realize.child_mesh
#print axioms EMG.Realize.child_mesh
#check EMG.Realize.child_grid
#print axioms EMG.Realize.child_grid
#check EMG.Realize.trial_law
#print axioms EMG.Realize.trial_law
#check EMG.Realize.trial_expectation
#print axioms EMG.Realize.trial_expectation

audit_group_5
#check EMG.Realize.level_trace
#print axioms EMG.Realize.level_trace
#check EMG.Realize.level_mesh
#print axioms EMG.Realize.level_mesh
#check EMG.Realize.pair_range
#print axioms EMG.Realize.pair_range
#check EMG.Realize.pair_mesh
#print axioms EMG.Realize.pair_mesh
#check EMG.Realize.even_estimate
#print axioms EMG.Realize.even_estimate

audit_group_5
#check EMG.Realize.inside_zero
#print axioms EMG.Realize.inside_zero
#check EMG.Realize.inside_self
#print axioms EMG.Realize.inside_self
#check EMG.Realize.inside_right
#print axioms EMG.Realize.inside_right
#check EMG.Realize.join_inside
#print axioms EMG.Realize.join_inside
#check EMG.Realize.nonnegative
#print axioms EMG.Realize.nonnegative

audit_group_5
#check EMG.Realize.spread_inside
#print axioms EMG.Realize.spread_inside
#check EMG.Realize.width_spec
#print axioms EMG.Realize.width_spec
#check EMG.Realize.width_min
#print axioms EMG.Realize.width_min
#check EMG.Realize.width_full
#print axioms EMG.Realize.width_full
#check EMG.Realize.width_empty
#print axioms EMG.Realize.width_empty

audit_group_5
#check EMG.Realize.fee_pos
#print axioms EMG.Realize.fee_pos
#check EMG.Realize.mean_full
#print axioms EMG.Realize.mean_full
#check EMG.Realize.mean_empty
#print axioms EMG.Realize.mean_empty
#check EMG.Realize.even_of_pair
#print axioms EMG.Realize.even_of_pair
#check EMG.Realize.next_mesh
#print axioms EMG.Realize.next_mesh

audit_group_5
#check EMG.Realize.program
#print axioms EMG.Realize.program
#check EMG.Realize.odd_of_cuts
#print axioms EMG.Realize.odd_of_cuts
#check EMG.Realize.pair_shift
#print axioms EMG.Realize.pair_shift
#check EMG.Realize.even_shift
#print axioms EMG.Realize.even_shift
#check EMG.Realize.realization
#print axioms EMG.Realize.realization

audit_group_5
#check EMG.Realize.shift_add
#print axioms EMG.Realize.shift_add
#check EMG.Realize.shift_odd
#print axioms EMG.Realize.shift_odd
#check EMG.Realize.centered_fits
#print axioms EMG.Realize.centered_fits
#check EMG.Realize.calc_norm
#print axioms EMG.Realize.calc_norm
#check EMG.Realize.calc_trace
#print axioms EMG.Realize.calc_trace

audit_group_5
#check EMG.Realize.spectral_rep
#print axioms EMG.Realize.spectral_rep
#check EMG.Realize.compress_apply
#print axioms EMG.Realize.compress_apply
#check EMG.Realize.compress_norm
#print axioms EMG.Realize.compress_norm
#check EMG.RealPlane.dot_symm
#print axioms EMG.RealPlane.dot_symm
#check EMG.RealPlane.dot_add
#print axioms EMG.RealPlane.dot_add

audit_group_5
#check EMG.RealPlane.dot_sub
#print axioms EMG.RealPlane.dot_sub
#check EMG.RealPlane.dot_smul
#print axioms EMG.RealPlane.dot_smul
#check EMG.RealPlane.smul_dot
#print axioms EMG.RealPlane.smul_dot
#check EMG.RealPlane.sub_dot
#print axioms EMG.RealPlane.sub_dot
#check EMG.RealPlane.add_dot
#print axioms EMG.RealPlane.add_dot

audit_group_5
#check EMG.RealPlane.positive
#print axioms EMG.RealPlane.positive
#check EMG.RealPlane.coordinate
#print axioms EMG.RealPlane.coordinate
#check EMG.RealPlane.definite
#print axioms EMG.RealPlane.definite
#check EMG.RealPlane.cross_left
#print axioms EMG.RealPlane.cross_left
#check EMG.RealPlane.cross_right
#print axioms EMG.RealPlane.cross_right

audit_group_5
#check EMG.RealPlane.lagrange
#print axioms EMG.RealPlane.lagrange
#check EMG.RealPlane.triple
#print axioms EMG.RealPlane.triple
#check EMG.RealPlane.cross_unit
#print axioms EMG.RealPlane.cross_unit
#check EMG.RealPlane.parseval_cross
#print axioms EMG.RealPlane.parseval_cross
#check EMG.RealPlane.overlap_le
#print axioms EMG.RealPlane.overlap_le

audit_group_5
#check EMG.RealPlane.parallel
#print axioms EMG.RealPlane.parallel
#check EMG.RealPlane.compact_sphere
#print axioms EMG.RealPlane.compact_sphere
#check EMG.RealPlane.matrix_cont
#print axioms EMG.RealPlane.matrix_cont
#check EMG.RealPlane.overlap_cont
#print axioms EMG.RealPlane.overlap_cont
#check EMG.RealPlane.overlap_project
#print axioms EMG.RealPlane.overlap_project

audit_group_5
#check EMG.RealPlane.exists_vector
#print axioms EMG.RealPlane.exists_vector
#check EMG.RealPlane.matrix_neg
#print axioms EMG.RealPlane.matrix_neg
#check EMG.RealPlane.project_eq
#print axioms EMG.RealPlane.project_eq
#check EMG.RealPlane.overlap_unit
#print axioms EMG.RealPlane.overlap_unit
#check EMG.RealPlane.overlap_range
#print axioms EMG.RealPlane.overlap_range

audit_group_5
#check EMG.RealPlane.overlap_symm
#print axioms EMG.RealPlane.overlap_symm
#check EMG.RealPlane.frame_cross
#print axioms EMG.RealPlane.frame_cross
#check EMG.RealPlane.complete
#print axioms EMG.RealPlane.complete
#check EMG.RealPlane.parseval
#print axioms EMG.RealPlane.parseval
#check EMG.RealPlane.hemisphere
#print axioms EMG.RealPlane.hemisphere

audit_group_5
#check EMG.RealPlane.residual
#print axioms EMG.RealPlane.residual
#check EMG.RealPlane.perpendicular
#print axioms EMG.RealPlane.perpendicular
#check EMG.RealPlane.initial_axis
#print axioms EMG.RealPlane.initial_axis
#check EMG.RealPlane.circle_ortho
#print axioms EMG.RealPlane.circle_ortho
#check EMG.RealPlane.circle_dot
#print axioms EMG.RealPlane.circle_dot

audit_group_5
#check EMG.RealPlane.lift_dot
#print axioms EMG.RealPlane.lift_dot
#check EMG.RealPlane.lift_unit
#print axioms EMG.RealPlane.lift_unit
#check EMG.RealPlane.lift_height
#print axioms EMG.RealPlane.lift_height
#check EMG.RealPlane.radial_angle
#print axioms EMG.RealPlane.radial_angle
#check EMG.RealPlane.chart_hit
#print axioms EMG.RealPlane.chart_hit

audit_group_5
#check EMG.RealPlane.chart_cover
#print axioms EMG.RealPlane.chart_cover
#check EMG.RealPlane.coordinates
#print axioms EMG.RealPlane.coordinates
#check EMG.RealPlane.plane_project
#print axioms EMG.RealPlane.plane_project
#check EMG.RealPlane.dot_eq_dotProduct
#print axioms EMG.RealPlane.dot_eq_dotProduct
#check EMG.RealPlane.frame_project
#print axioms EMG.RealPlane.frame_project

audit_group_5
#check EMG.RealPlane.quotient_fibers
#print axioms EMG.RealPlane.quotient_fibers
#check EMG.RealPlane.quotient_surjective
#print axioms EMG.RealPlane.quotient_surjective
#check EMG.RealPlane.quotient_topology
#print axioms EMG.RealPlane.quotient_topology
#check EMG.RealPlane.projector_project
#print axioms EMG.RealPlane.projector_project
#check EMG.RealPlane.projector_action
#print axioms EMG.RealPlane.projector_action

audit_group_5
#check EMG.RealPlane.projector_range
#print axioms EMG.RealPlane.projector_range
#check EMG.RealPlane.projector_trace
#print axioms EMG.RealPlane.projector_trace
#check EMG.RealPlane.projector_idempotent
#print axioms EMG.RealPlane.projector_idempotent
#check EMG.RealPlane.projector_symm
#print axioms EMG.RealPlane.projector_symm
#check EMG.RealPlane.plane_trace
#print axioms EMG.RealPlane.plane_trace

audit_group_5
#check EMG.RealRetraction.squares
#print axioms EMG.RealRetraction.squares
#check EMG.RealRetraction.inc_norm
#print axioms EMG.RealRetraction.inc_norm
#check EMG.RealRetraction.norm_re
#print axioms EMG.RealRetraction.norm_re
#check EMG.RealRetraction.act_re
#print axioms EMG.RealRetraction.act_re
#check EMG.RealRetraction.act_im
#print axioms EMG.RealRetraction.act_im

audit_group_5
#check EMG.RealRetraction.act_inc
#print axioms EMG.RealRetraction.act_inc
#check EMG.RealRetraction.contraction
#print axioms EMG.RealRetraction.contraction
#check EMG.RealRetraction.inclusion
#print axioms EMG.RealRetraction.inclusion
#check EMG.RealSlice.reproduce
#print axioms EMG.RealSlice.reproduce
#check EMG.RealSlice.secant_identity
#print axioms EMG.RealSlice.secant_identity

audit_group_5
#check EMG.RealSlice.secant
#print axioms EMG.RealSlice.secant
#check EMG.RealSlice.continuous_fit
#print axioms EMG.RealSlice.continuous_fit
#check EMG.RealSlice.fit
#print axioms EMG.RealSlice.fit
#check EMG.RealSlice.endpoint
#print axioms EMG.RealSlice.endpoint
#check EMG.RealSlice.distance
#print axioms EMG.RealSlice.distance

audit_group_5
#check EMG.RealSlice.split_pair
#print axioms EMG.RealSlice.split_pair
#check EMG.RealSlice.pair
#print axioms EMG.RealSlice.pair
#check EMG.RealSlice.realSlices
#print axioms EMG.RealSlice.realSlices
#check EMG.RealSlice.unrestricted
#print axioms EMG.RealSlice.unrestricted
#check EMG.RealRetraction.real_retract
#print axioms EMG.RealRetraction.real_retract

audit_group_5
#check EMG.Operator.corner_fixed
#print axioms EMG.Operator.corner_fixed
#check EMG.Operator.Halves.swap
#print axioms EMG.Operator.Halves.swap
#check EMG.Operator.Halves.sub
#print axioms EMG.Operator.Halves.sub
#check EMG.Operator.Halves.disjoint
#print axioms EMG.Operator.Halves.disjoint
#check EMG.Operator.side_in_corner
#print axioms EMG.Operator.side_in_corner

audit_group_5
#check EMG.Operator.side_corner_cost
#print axioms EMG.Operator.side_corner_cost
#check EMG.Operator.sub_tile
#print axioms EMG.Operator.sub_tile
#check EMG.Operator.split_tile
#print axioms EMG.Operator.split_tile
#check EMG.Operator.merge_tile
#print axioms EMG.Operator.merge_tile
#check EMG.Operator.reducing_orthogonal
#print axioms EMG.Operator.reducing_orthogonal

audit_group_5
#check EMG.Operator.half_spare
#print axioms EMG.Operator.half_spare
#check EMG.Operator.column_cost
#print axioms EMG.Operator.column_cost
#check EMG.Operator.orthogonal_tile
#print axioms EMG.Operator.orthogonal_tile
#check EMG.Operator.two_columns
#print axioms EMG.Operator.two_columns
#check EMG.Operator.proper_tile
#print axioms EMG.Operator.proper_tile

audit_group_5
#check EMG.Operator.support_pair
#print axioms EMG.Operator.support_pair
#check EMG.Operator.reflect_side
#print axioms EMG.Operator.reflect_side
#check EMG.Operator.small_row
#print axioms EMG.Operator.small_row
#check EMG.Operator.finite_rectangle
#print axioms EMG.Operator.finite_rectangle
#check EMG.Operator.proper_rectangle
#print axioms EMG.Operator.proper_rectangle

audit_group_5
#check EMG.Operator.link_star
#print axioms EMG.Operator.link_star
#check EMG.Operator.FrameCuts.source
#print axioms EMG.Operator.FrameCuts.source
#check EMG.Operator.FrameCuts.product
#print axioms EMG.Operator.FrameCuts.product
#check EMG.Operator.FrameCuts.rows
#print axioms EMG.Operator.FrameCuts.rows
#check EMG.Operator.full_frame
#print axioms EMG.Operator.full_frame

audit_group_5
#check EMG.Operator.side_homog
#print axioms EMG.Operator.side_homog
#check EMG.Operator.RowCuts.next
#print axioms EMG.Operator.RowCuts.next
#check EMG.Operator.RowCuts.inside
#print axioms EMG.Operator.RowCuts.inside
#check EMG.Operator.add_cut
#print axioms EMG.Operator.add_cut
#check EMG.Operator.RowCuts.head
#print axioms EMG.Operator.RowCuts.head

audit_group_5
#check EMG.Operator.walk_zero
#print axioms EMG.Operator.walk_zero
#check EMG.Operator.walk_end
#print axioms EMG.Operator.walk_end
#check EMG.Operator.walk_proj
#print axioms EMG.Operator.walk_proj
#check EMG.Operator.mirror_add
#print axioms EMG.Operator.mirror_add
#check EMG.Operator.walk_step
#print axioms EMG.Operator.walk_step

audit_group_5
#check EMG.Operator.walk_row
#print axioms EMG.Operator.walk_row
#check EMG.Operator.two_rows
#print axioms EMG.Operator.two_rows
#check EMG.Operator.row_telescope
#print axioms EMG.Operator.row_telescope
#check EMG.Operator.tile_homog
#print axioms EMG.Operator.tile_homog
#check EMG.Operator.tile_unit
#print axioms EMG.Operator.tile_unit

audit_group_5
#check EMG.Operator.row_tile
#print axioms EMG.Operator.row_tile
#check EMG.Operator.finite_tile
#print axioms EMG.Operator.finite_tile
#check EMG.Operator.tile_restrict
#print axioms EMG.Operator.tile_restrict
#check EMG.Operator.cross_norm
#print axioms EMG.Operator.cross_norm
#check EMG.Operator.reflection_of_linear
#print axioms EMG.Operator.reflection_of_linear

audit_group_5
#check EMG.Operator.reflection_pair
#print axioms EMG.Operator.reflection_pair
#check EMG.Operator.reflection_lift
#print axioms EMG.Operator.reflection_lift
#check EMG.Operator.shift_unit
#print axioms EMG.Operator.shift_unit
#check EMG.Operator.shift_root_sq
#print axioms EMG.Operator.shift_root_sq
#check EMG.Operator.fixed_root
#print axioms EMG.Operator.fixed_root

audit_group_5
#check EMG.Operator.shift_factor
#print axioms EMG.Operator.shift_factor
#check EMG.Operator.swap_symmetry
#print axioms EMG.Operator.swap_symmetry
#check EMG.Operator.range_projection
#print axioms EMG.Operator.range_projection
#check EMG.Operator.orthogonal_lifts
#print axioms EMG.Operator.orthogonal_lifts
#check EMG.Operator.diagonal_sum
#print axioms EMG.Operator.diagonal_sum

audit_group_5
#check EMG.Operator.pair_average
#print axioms EMG.Operator.pair_average
#check EMG.Operator.average_sum
#print axioms EMG.Operator.average_sum
#check EMG.Operator.balanced_test
#print axioms EMG.Operator.balanced_test
#check EMG.Operator.pair_corner_test
#print axioms EMG.Operator.pair_corner_test
#check EMG.Operator.shift_cost
#print axioms EMG.Operator.shift_cost

audit_group_5
#check EMG.Reflected.anti
#print axioms EMG.Reflected.anti
#check EMG.Reflected.reflect
#print axioms EMG.Reflected.reflect
#check EMG.Reflected.rotation_mul
#print axioms EMG.Reflected.rotation_mul
#check EMG.Reflected.rotation_self
#print axioms EMG.Reflected.rotation_self
#check EMG.Reflected.weights
#print axioms EMG.Reflected.weights

audit_group_5
#check EMG.Reflected.pair_identities
#print axioms EMG.Reflected.pair_identities
#check EMG.RegularGraph.gap_of_adjacency
#print axioms EMG.RegularGraph.gap_of_adjacency
#check EMG.RegularGraph.perfect
#print axioms EMG.RegularGraph.perfect
#check EMG.RegularGraph.factorization
#print axioms EMG.RegularGraph.factorization
#check EMG.RegularGraph.transport_gap
#print axioms EMG.RegularGraph.transport_gap

audit_group_5
#check EMG.RegularGraph.orient_preserving
#print axioms EMG.RegularGraph.orient_preserving
#check EMG.RegularGraph.orient
#print axioms EMG.RegularGraph.orient
#check EMG.RegularGraph.imbalance
#print axioms EMG.RegularGraph.imbalance
#check EMG.RegularGraph.spectral_boundary
#print axioms EMG.RegularGraph.spectral_boundary
#check EMG.RegularGraph.boundary
#print axioms EMG.RegularGraph.boundary

audit_group_5
#check EMG.RegularGraph.flag_values
#print axioms EMG.RegularGraph.flag_values
#check EMG.RegularGraph.capacity_identity
#print axioms EMG.RegularGraph.capacity_identity
#check EMG.RegularGraph.capacity_bound
#print axioms EMG.RegularGraph.capacity_bound
#check EMG.RegularGraph.supply_zero
#print axioms EMG.RegularGraph.supply_zero
#check EMG.RegularGraph.supply_bound
#print axioms EMG.RegularGraph.supply_bound

audit_group_5
#check EMG.RegularGraph.routing_of_gap
#print axioms EMG.RegularGraph.routing_of_gap
#check EMG.RegularGraph.routing_family
#print axioms EMG.RegularGraph.routing_family
#check EMG.RegularGraph.seven_regular
#print axioms EMG.RegularGraph.seven_regular
#check EMG.RegularGraph.mss
#print axioms EMG.RegularGraph.mss
#check EMG.RegularGraph.unbounded_routing
#print axioms EMG.RegularGraph.unbounded_routing

audit_group_5
#check EMG.Boolean.family
#print axioms EMG.Boolean.family
#check EMG.Boolean.list_estimate
#print axioms EMG.Boolean.list_estimate
#check EMG.Boolean.indicator_correction
#print axioms EMG.Boolean.indicator_correction
#check EMG.Boolean.additive_approximation
#print axioms EMG.Boolean.additive_approximation
#check EMG.Boolean.difference_approximation
#print axioms EMG.Boolean.difference_approximation

audit_group_5
#check EMG.Charges.additive_charge
#print axioms EMG.Charges.additive_charge
#check EMG.Charges.projection_fit
#print axioms EMG.Charges.projection_fit
#check EMG.Charges.operator_charge
#print axioms EMG.Charges.operator_charge
#check EMG.Charges.clopen_approximation
#print axioms EMG.Charges.clopen_approximation
#check EMG.Fields.fit_of_refinement
#print axioms EMG.Fields.fit_of_refinement

audit_group_5
#check EMG.Sharp.Supplied.abelian
#print axioms EMG.Sharp.Supplied.abelian
#check EMG.Sharp.Supplied.theorem_of_bands
#print axioms EMG.Sharp.Supplied.theorem_of_bands
#check EMG.Sharp.Supplied.complex_unrestricted
#print axioms EMG.Sharp.Supplied.complex_unrestricted
#check EMG.Sharp.Supplied.complex_borel
#print axioms EMG.Sharp.Supplied.complex_borel
#check EMG.Sharp.Supplied.real_unrestricted
#print axioms EMG.Sharp.Supplied.real_unrestricted

audit_group_5
#check EMG.Sharp.Supplied.real_borel
#print axioms EMG.Sharp.Supplied.real_borel
#check EMG.Sharp.Supplied.jordan
#print axioms EMG.Sharp.Supplied.jordan
#check EMG.Sharp.Supplied.jordan_unrestricted
#print axioms EMG.Sharp.Supplied.jordan_unrestricted
#check EMG.Sharp.Supplied.jordan_borel
#print axioms EMG.Sharp.Supplied.jordan_borel
#check EMG.RegularGraph.bipartiteIndex_exists
#print axioms EMG.RegularGraph.bipartiteIndex_exists

audit_group_5
#check EMG.RegularGraph.BipartiteIndex.row
#print axioms EMG.RegularGraph.BipartiteIndex.row
#check EMG.RegularGraph.BipartiteIndex.column
#print axioms EMG.RegularGraph.BipartiteIndex.column
#check EMG.RegularGraph.BipartiteIndex.degrees
#print axioms EMG.RegularGraph.BipartiteIndex.degrees
#check EMG.RegularGraph.BipartiteIndex.simple
#print axioms EMG.RegularGraph.BipartiteIndex.simple
#check EMG.RegularGraph.BipartiteIndex.sum_weight
#print axioms EMG.RegularGraph.BipartiteIndex.sum_weight

audit_group_5
#check EMG.RegularGraph.BipartiteIndex.adjacency
#print axioms EMG.RegularGraph.BipartiteIndex.adjacency
#check EMG.RegularGraph.BipartiteIndex.upper
#print axioms EMG.RegularGraph.BipartiteIndex.upper
#check EMG.RegularGraph.sum_support
#print axioms EMG.RegularGraph.sum_support
#check EMG.RegularGraph.support_degree
#print axioms EMG.RegularGraph.support_degree
#check EMG.RegularGraph.interlacing
#print axioms EMG.RegularGraph.interlacing

audit_group_5
#check EMG.reflection
#print axioms EMG.reflection
#check EMG.reflected_split
#print axioms EMG.reflected_split
#check EMG.auxiliary_corner
#print axioms EMG.auxiliary_corner
#check EMG.corner_bound
#print axioms EMG.corner_bound
#check EMG.copy_defect
#print axioms EMG.copy_defect

audit_group_5
#check EMG.copy_sum
#print axioms EMG.copy_sum
#check EMG.finite_support
#print axioms EMG.finite_support
#check EMG.infinite_support
#print axioms EMG.infinite_support
#check EMG.row_flip
#print axioms EMG.row_flip
#check EMG.chain_step
#print axioms EMG.chain_step

audit_group_5
#check EMG.telescope
#print axioms EMG.telescope
#check EMG.rectangle
#print axioms EMG.rectangle
#check EMG.digit_merge
#print axioms EMG.digit_merge
#check EMG.three_errors
#print axioms EMG.three_errors
#check EMG.path_bound
#print axioms EMG.path_bound

audit_group_5
#check EMG.Operator.copy_source
#print axioms EMG.Operator.copy_source
#check EMG.Operator.copy_range
#print axioms EMG.Operator.copy_range
#check EMG.Operator.below_reverse
#print axioms EMG.Operator.below_reverse
#check EMG.Operator.cut_remainder
#print axioms EMG.Operator.cut_remainder
#check EMG.Operator.FactorMeasure.upper
#print axioms EMG.Operator.FactorMeasure.upper

audit_group_5
#check EMG.Operator.FactorMeasure.copy_le
#print axioms EMG.Operator.FactorMeasure.copy_le
#check EMG.Operator.FactorMeasure.place
#print axioms EMG.Operator.FactorMeasure.place
#check EMG.Operator.FactorMeasure.rank_piece
#print axioms EMG.Operator.FactorMeasure.rank_piece
#check EMG.Operator.RowCuts.append
#print axioms EMG.Operator.RowCuts.append
#check EMG.Operator.FactorMeasure.partition
#print axioms EMG.Operator.FactorMeasure.partition

audit_group_5
#check EMG.Operator.FactorMeasure.ninths
#print axioms EMG.Operator.FactorMeasure.ninths
#check EMG.Operator.FactorMeasure.large_rows
#print axioms EMG.Operator.FactorMeasure.large_rows
#check EMG.Operator.FactorMeasure.small_rows
#print axioms EMG.Operator.FactorMeasure.small_rows
#check EMG.Operator.FactorMeasure.joint_size
#print axioms EMG.Operator.FactorMeasure.joint_size
#check EMG.Operator.FactorMeasure.triple
#print axioms EMG.Operator.FactorMeasure.triple

audit_group_5
#check EMG.Operator.FactorMeasure.enlarge_three
#print axioms EMG.Operator.FactorMeasure.enlarge_three
#check EMG.Operator.FactorMeasure.small_local
#print axioms EMG.Operator.FactorMeasure.small_local
#check EMG.Operator.turn_inside
#print axioms EMG.Operator.turn_inside
#check EMG.Operator.turn_unit
#print axioms EMG.Operator.turn_unit
#check EMG.Operator.turn_outside
#print axioms EMG.Operator.turn_outside

audit_group_5
#check EMG.Operator.turn_shift
#print axioms EMG.Operator.turn_shift
#check EMG.Operator.pair_centered
#print axioms EMG.Operator.pair_centered
#check EMG.Operator.centered_cost
#print axioms EMG.Operator.centered_cost
#check EMG.Operator.FactorMeasure.compare_shift
#print axioms EMG.Operator.FactorMeasure.compare_shift
#check EMG.Operator.FactorMeasure.large_local
#print axioms EMG.Operator.FactorMeasure.large_local

audit_group_5
#check EMG.Operator.finite_real_values
#print axioms EMG.Operator.finite_real_values
#check EMG.Operator.inverse_root_support
#print axioms EMG.Operator.inverse_root_support
#check EMG.Operator.supports_of_finite_spectrum
#print axioms EMG.Operator.supports_of_finite_spectrum
#check EMG.Operator.finite_right_supports
#print axioms EMG.Operator.finite_right_supports
#check EMG.Operator.FactorMeasure.ninth_rectangle
#print axioms EMG.Operator.FactorMeasure.ninth_rectangle

audit_group_5
#check EMG.Operator.FactorMeasure.rank_rectangle
#print axioms EMG.Operator.FactorMeasure.rank_rectangle
#check EMG.Operator.join_copy
#print axioms EMG.Operator.join_copy
#check EMG.Operator.rank_comparison
#print axioms EMG.Operator.rank_comparison
#check EMG.Operator.matrix_integral
#print axioms EMG.Operator.matrix_integral
#check EMG.Operator.matrix_faithful
#print axioms EMG.Operator.matrix_faithful

audit_group_5
#check EMG.Operator.matrix_linking
#print axioms EMG.Operator.matrix_linking
#check EMG.Operator.matrix_seed
#print axioms EMG.Operator.matrix_seed
#check EMG.Operator.matrix_rectangle
#print axioms EMG.Operator.matrix_rectangle
#check EMG.Operator.matrix_large_rectangle
#print axioms EMG.Operator.matrix_large_rectangle
#check EMG.Sharp.row_certificate
#print axioms EMG.Sharp.row_certificate

audit_group_5
#check EMG.Sharp.row_from_copies
#print axioms EMG.Sharp.row_from_copies
#check EMG.ScalarFit.on_ray
#print axioms EMG.ScalarFit.on_ray
#check EMG.ScalarFit.bounded
#print axioms EMG.ScalarFit.bounded
#check EMG.ScalarFit.frame
#print axioms EMG.ScalarFit.frame
#check EMG.ScalarFit.unrestricted
#print axioms EMG.ScalarFit.unrestricted

audit_group_5
#check EMG.ScalarFit.measurable
#print axioms EMG.ScalarFit.measurable
#check EMG.ScalarFit.local_borel
#print axioms EMG.ScalarFit.local_borel
#check EMG.bits_eq
#print axioms EMG.bits_eq
#check EMG.bits_lt
#print axioms EMG.bits_lt
#check EMG.width_eq
#print axioms EMG.width_eq

audit_group_5
#check EMG.width_pos
#print axioms EMG.width_pos
#check EMG.limit_pos
#print axioms EMG.limit_pos
#check EMG.slices_pos
#print axioms EMG.slices_pos
#check EMG.width_real
#print axioms EMG.width_real
#check EMG.slices_real
#print axioms EMG.slices_real

audit_group_5
#check EMG.slice_count
#print axioms EMG.slice_count
#check EMG.width_large
#print axioms EMG.width_large
#check EMG.leaf_ratio
#print axioms EMG.leaf_ratio
#check EMG.slices_count
#print axioms EMG.slices_count
#check EMG.bw_pos
#print axioms EMG.bw_pos

audit_group_5
#check EMG.effective_factor
#print axioms EMG.effective_factor
#check EMG.effective_cap
#print axioms EMG.effective_cap
#check EMG.unrestricted_cap
#print axioms EMG.unrestricted_cap
#check EMG.borel_cap
#print axioms EMG.borel_cap
#check EMG.exponent_bound
#print axioms EMG.exponent_bound

audit_group_5
#check EMG.exponential_compare
#print axioms EMG.exponential_compare
#check EMG.huge_cap
#print axioms EMG.huge_cap
#check EMG.Separation.single_sum
#print axioms EMG.Separation.single_sum
#check EMG.Separation.product_dual
#print axioms EMG.Separation.product_dual
#check EMG.Separation.mem_attainable
#print axioms EMG.Separation.mem_attainable

audit_group_5
#check EMG.Separation.closure_of_support
#print axioms EMG.Separation.closure_of_support
#check EMG.Separation.closure_of_poincare
#print axioms EMG.Separation.closure_of_poincare
#check EMG.Separation.constant_of_gap
#print axioms EMG.Separation.constant_of_gap
#check EMG.Separation.edge_div
#print axioms EMG.Separation.edge_div
#check EMG.Separation.routed_edge
#print axioms EMG.Separation.routed_edge

audit_group_5
#check EMG.Separation.routed_of_gap
#print axioms EMG.Separation.routed_of_gap
#check EMG.Separation.route_vector
#print axioms EMG.Separation.route_vector
#check EMG.Separation.repair_bound
#print axioms EMG.Separation.repair_bound
#check EMG.Separation.flow_eta_of_closure
#print axioms EMG.Separation.flow_eta_of_closure
#check EMG.Separation.flow_eta
#print axioms EMG.Separation.flow_eta

audit_group_5
#check EMG.Separation.extend_gradient
#print axioms EMG.Separation.extend_gradient
#check EMG.Separation.edge_functionals
#print axioms EMG.Separation.edge_functionals
#check EMG.Separation.predual_pairing
#print axioms EMG.Separation.predual_pairing
#check EMG.Separation.exact_of_predual_support
#print axioms EMG.Separation.exact_of_predual_support
#check EMG.Separation.flow_exact
#print axioms EMG.Separation.flow_exact

audit_group_5
#check EMG.Separation.exact_of_proper
#print axioms EMG.Separation.exact_of_proper
#check EMG.Separation.exact_of_corners
#print axioms EMG.Separation.exact_of_corners
#check EMG.Separation.eta_of_corners
#print axioms EMG.Separation.eta_of_corners
#check EMG.SharedAngles.cover
#print axioms EMG.SharedAngles.cover
#check EMG.SharedAngles.covers
#print axioms EMG.SharedAngles.covers

audit_group_5
#check EMG.SharedAngles.excluded_angle
#print axioms EMG.SharedAngles.excluded_angle
#check EMG.SharedAngles.rank_peak
#print axioms EMG.SharedAngles.rank_peak
#check EMG.SharedAngles.complexOdd_peak
#print axioms EMG.SharedAngles.complexOdd_peak
#check EMG.SharedAngles.latitudeThree_peak
#print axioms EMG.SharedAngles.latitudeThree_peak
#check EMG.SharedAngles.latitudeFour_peak
#print axioms EMG.SharedAngles.latitudeFour_peak

audit_group_5
#check EMG.SharedAngles.latitudeEight_peak
#print axioms EMG.SharedAngles.latitudeEight_peak
#check EMG.SharedAngles.reflected_peak
#print axioms EMG.SharedAngles.reflected_peak
#check EMG.SharedLine.ComplexPlane.compact
#print axioms EMG.SharedLine.ComplexPlane.compact
#check EMG.SharedLine.ComplexPlane.cont
#print axioms EMG.SharedLine.ComplexPlane.cont
#check EMG.SharedLine.ComplexPlane.overlap
#print axioms EMG.SharedLine.ComplexPlane.overlap

audit_group_5
#check EMG.SharedLine.ComplexPlane.orth
#print axioms EMG.SharedLine.ComplexPlane.orth
#check EMG.SharedLine.ComplexPlane.symm
#print axioms EMG.SharedLine.ComplexPlane.symm
#check EMG.SharedLine.ComplexPlane.proportional
#print axioms EMG.SharedLine.ComplexPlane.proportional
#check EMG.SharedLine.ComplexPlane.unit
#print axioms EMG.SharedLine.ComplexPlane.unit
#check EMG.SharedLine.ComplexPlane.sum
#print axioms EMG.SharedLine.ComplexPlane.sum

audit_group_5
#check EMG.SharedLine.ComplexPlane.common
#print axioms EMG.SharedLine.ComplexPlane.common
#check EMG.SharedLine.ComplexPlane.expand
#print axioms EMG.SharedLine.ComplexPlane.expand
#check EMG.SharedLine.ComplexPlane.normal_unique
#print axioms EMG.SharedLine.ComplexPlane.normal_unique
#check EMG.SharedLine.ComplexPlane.incidence
#print axioms EMG.SharedLine.ComplexPlane.incidence
#check EMG.SharedLine.ComplexPlane.slice_overlap
#print axioms EMG.SharedLine.ComplexPlane.slice_overlap

audit_group_5
#check EMG.SharedCosts.unrestricted
#print axioms EMG.SharedCosts.unrestricted
#check EMG.SharedCosts.borel
#print axioms EMG.SharedCosts.borel
#check EMG.SharedCosts.low_orders
#print axioms EMG.SharedCosts.low_orders
#check EMG.SharedLine.localLower
#print axioms EMG.SharedLine.localLower
#check EMG.SharedLine.boundedLocal
#print axioms EMG.SharedLine.boundedLocal

audit_group_5
#check EMG.SharedLine.upper_le
#print axioms EMG.SharedLine.upper_le
#check EMG.SharedLine.le_upper
#print axioms EMG.SharedLine.le_upper
#check EMG.SharedLine.near_upper
#print axioms EMG.SharedLine.near_upper
#check EMG.SharedLine.approach
#print axioms EMG.SharedLine.approach
#check EMG.SharedLine.upper_semicontinuous
#print axioms EMG.SharedLine.upper_semicontinuous

audit_group_5
#check EMG.SharedLine.neg_bound
#print axioms EMG.SharedLine.neg_bound
#check EMG.SharedLine.mid_measurable
#print axioms EMG.SharedLine.mid_measurable
#check EMG.SharedLine.mid_bound
#print axioms EMG.SharedLine.mid_bound
#check EMG.SharedLine.mid_distance
#print axioms EMG.SharedLine.mid_distance
#check EMG.SharedLine.oriented
#print axioms EMG.SharedLine.oriented

audit_group_5
#check EMG.SharedLine.mid_difference
#print axioms EMG.SharedLine.mid_difference
#check EMG.SharedThree.Grouped.bound
#print axioms EMG.SharedThree.Grouped.bound
#check EMG.SharedThree.Fibre.total_eq
#print axioms EMG.SharedThree.Fibre.total_eq
#check EMG.SharedThree.direction_bound
#print axioms EMG.SharedThree.direction_bound
#check EMG.SharedThree.Position.bound
#print axioms EMG.SharedThree.Position.bound

audit_group_5
#check EMG.SharedThree.three_fit
#print axioms EMG.SharedThree.three_fit
#check EMG.SharedField.rank_bound
#print axioms EMG.SharedField.rank_bound
#check EMG.SharedField.symmetric_bound
#print axioms EMG.SharedField.symmetric_bound
#check EMG.SharedField.BalancedAxis.bound
#print axioms EMG.SharedField.BalancedAxis.bound
#check EMG.SharedField.complex_bound
#print axioms EMG.SharedField.complex_bound

audit_group_5
#check EMG.SharedField.real_borel_bound
#print axioms EMG.SharedField.real_borel_bound
#check EMG.SharedField.real_unrestricted_bound
#print axioms EMG.SharedField.real_unrestricted_bound
#check EMG.SharedField.corner_fit
#print axioms EMG.SharedField.corner_fit
#check EMG.SharedField.complex_corner
#print axioms EMG.SharedField.complex_corner
#check EMG.SharedField.real_corner_unrestricted
#print axioms EMG.SharedField.real_corner_unrestricted

audit_group_5
#check EMG.SharedField.real_corner_borel
#print axioms EMG.SharedField.real_corner_borel
#check EMG.SharedFour.cube_average
#print axioms EMG.SharedFour.cube_average
#check EMG.SharedFour.cube_bound
#print axioms EMG.SharedFour.cube_bound
#check EMG.SharedFour.Cube.bound
#print axioms EMG.SharedFour.Cube.bound
#check EMG.SharedFour.square_bound
#print axioms EMG.SharedFour.square_bound

audit_group_5
#check EMG.SharedFour.Square.bound
#print axioms EMG.SharedFour.Square.bound
#check EMG.SharedFour.Comparison.bound
#print axioms EMG.SharedFour.Comparison.bound
#check EMG.SharedFour.EvenStep.bound
#print axioms EMG.SharedFour.EvenStep.bound
#check EMG.SharedFour.Peeling.bound
#print axioms EMG.SharedFour.Peeling.bound
#check EMG.SharedFour.fourth_fit
#print axioms EMG.SharedFour.fourth_fit

audit_group_5
#check EMG.SharedFour.low_orders
#print axioms EMG.SharedFour.low_orders
#check EMG.SharedLine.Incidence.completion
#print axioms EMG.SharedLine.Incidence.completion
#check EMG.SharedLine.unique_normal
#print axioms EMG.SharedLine.unique_normal
#check EMG.SharedLine.plane_incidence
#print axioms EMG.SharedLine.plane_incidence
#check EMG.SharedLine.Slices.near
#print axioms EMG.SharedLine.Slices.near

audit_group_5
#check EMG.SharedLine.local_width
#print axioms EMG.SharedLine.local_width
#check EMG.SharedLine.weight_mass
#print axioms EMG.SharedLine.weight_mass
#check EMG.SharedLine.beta_mass
#print axioms EMG.SharedLine.beta_mass
#check EMG.SharedLine.tail_integral
#print axioms EMG.SharedLine.tail_integral
#check EMG.SharedLine.column
#print axioms EMG.SharedLine.column

audit_group_5
#check EMG.SharedLine.real_marginal
#print axioms EMG.SharedLine.real_marginal
#check EMG.SharedLine.Coupling.estimate
#print axioms EMG.SharedLine.Coupling.estimate
#check EMG.SharedLine.Representation.fit
#print axioms EMG.SharedLine.Representation.fit
#check EMG.SharedLine.complex_representation
#print axioms EMG.SharedLine.complex_representation
#check EMG.SharedLine.height_density
#print axioms EMG.SharedLine.height_density

audit_group_5
#check EMG.SharedLine.real_representation
#print axioms EMG.SharedLine.real_representation
#check EMG.SharedLine.density_nonneg
#print axioms EMG.SharedLine.density_nonneg
#check EMG.SharedLine.column_integrable
#print axioms EMG.SharedLine.column_integrable
#check EMG.SharedLine.column_norm
#print axioms EMG.SharedLine.column_norm
#check EMG.SharedLine.weighted_integrable
#print axioms EMG.SharedLine.weighted_integrable

audit_group_5
#check EMG.SharedLine.triangle_integrable
#print axioms EMG.SharedLine.triangle_integrable
#check EMG.SharedLine.real_density
#print axioms EMG.SharedLine.real_density
#check EMG.SharedLine.real_height_representation
#print axioms EMG.SharedLine.real_height_representation
#check EMG.SharedLine.complex_beta_identity
#print axioms EMG.SharedLine.complex_beta_identity
#check EMG.SharedLine.complex_height_representation
#print axioms EMG.SharedLine.complex_height_representation

audit_group_5
#check EMG.SharedPair.corner_of_fit
#print axioms EMG.SharedPair.corner_of_fit
#check EMG.SharedPair.single
#print axioms EMG.SharedPair.single
#check EMG.SharedPair.complex
#print axioms EMG.SharedPair.complex
#check EMG.SharedPair.real
#print axioms EMG.SharedPair.real
#check EMG.SharedLine.predecessor
#print axioms EMG.SharedLine.predecessor

audit_group_5
#check EMG.SharedLine.Cap.bottom
#print axioms EMG.SharedLine.Cap.bottom
#check EMG.SharedLine.Cap.slide
#print axioms EMG.SharedLine.Cap.slide
#check EMG.SharedLine.Cap.step
#print axioms EMG.SharedLine.Cap.step
#check EMG.SharedLine.scale_pos
#print axioms EMG.SharedLine.scale_pos
#check EMG.SharedLine.scale_bound
#print axioms EMG.SharedLine.scale_bound

audit_group_5
#check EMG.SharedLine.Cap.low
#print axioms EMG.SharedLine.Cap.low
#check EMG.SharedLine.pole
#print axioms EMG.SharedLine.pole
#check EMG.SharedLine.midpoint
#print axioms EMG.SharedLine.midpoint
#check EMG.SharedLine.scalar_fit
#print axioms EMG.SharedLine.scalar_fit
#check EMG.SharedLine.shared_of_pair
#print axioms EMG.SharedLine.shared_of_pair

audit_group_5
#check EMG.SharedLine.scalar_relation
#print axioms EMG.SharedLine.scalar_relation
#check EMG.SharedLine.real_relation
#print axioms EMG.SharedLine.real_relation
#check EMG.SharedLine.complex_relation
#print axioms EMG.SharedLine.complex_relation
#check EMG.SharedThree.signed_bound
#print axioms EMG.SharedThree.signed_bound
#check EMG.SharedThree.Chart.compare
#print axioms EMG.SharedThree.Chart.compare

audit_group_5
#check EMG.SharedThree.fit
#print axioms EMG.SharedThree.fit
#check EMG.Sharp.abelian
#print axioms EMG.Sharp.abelian
#check EMG.Sharp.corner_average
#print axioms EMG.Sharp.corner_average
#check EMG.Sharp.copy_sum
#print axioms EMG.Sharp.copy_sum
#check EMG.Sharp.copy_fit
#print axioms EMG.Sharp.copy_fit

audit_group_5
#check EMG.Sharp.infinite
#print axioms EMG.Sharp.infinite
#check EMG.Sharp.spectral
#print axioms EMG.Sharp.spectral
#check EMG.Sharp.row_multiplier
#print axioms EMG.Sharp.row_multiplier
#check EMG.Sharp.pair_price
#print axioms EMG.Sharp.pair_price
#check EMG.Sharp.low_price
#print axioms EMG.Sharp.low_price

audit_group_5
#check EMG.Sharp.proper_price
#print axioms EMG.Sharp.proper_price
#check EMG.Sharp.discount
#print axioms EMG.Sharp.discount
#check EMG.Sharp.finite_price
#print axioms EMG.Sharp.finite_price
#check EMG.Sharp.total_price
#print axioms EMG.Sharp.total_price
#check EMG.Sharp.prices_nonneg
#print axioms EMG.Sharp.prices_nonneg

audit_group_5
#check EMG.Sharp.absorb
#print axioms EMG.Sharp.absorb
#check EMG.Sharp.split_price
#print axioms EMG.Sharp.split_price
#check EMG.SharpCapacity.gap_pos
#print axioms EMG.SharpCapacity.gap_pos
#check EMG.SharpCapacity.capacity_pos
#print axioms EMG.SharpCapacity.capacity_pos
#check EMG.SharpCapacity.kappa_eq
#print axioms EMG.SharpCapacity.kappa_eq

audit_group_5
#check EMG.SharpCapacity.kappa_bounds
#print axioms EMG.SharpCapacity.kappa_bounds
#check EMG.SharpCapacity.TraceData.modulus
#print axioms EMG.SharpCapacity.TraceData.modulus
#check EMG.SharpCapacity.TraceData.calculus
#print axioms EMG.SharpCapacity.TraceData.calculus
#check EMG.SharpCapacity.finite_poincare
#print axioms EMG.SharpCapacity.finite_poincare
#check EMG.SharpCapacity.predual_poincare
#print axioms EMG.SharpCapacity.predual_poincare

audit_group_5
#check EMG.SharpCapacity.poincare
#print axioms EMG.SharpCapacity.poincare
#check EMG.SharpCapacity.exact_flow
#print axioms EMG.SharpCapacity.exact_flow
#check EMG.SharpCapacity.flow_eta
#print axioms EMG.SharpCapacity.flow_eta
#check EMG.SharpCapacity.incidence
#print axioms EMG.SharpCapacity.incidence
#check EMG.SharpCapacity.cancellation
#print axioms EMG.SharpCapacity.cancellation

audit_group_5
#check EMG.SharpCapacity.block_cost
#print axioms EMG.SharpCapacity.block_cost
#check EMG.SharpCapacity.reverse_root
#print axioms EMG.SharpCapacity.reverse_root
#check EMG.SharpCapacity.vertex_cost
#print axioms EMG.SharpCapacity.vertex_cost
#check EMG.SharpCapacity.flow_bound
#print axioms EMG.SharpCapacity.flow_bound
#check EMG.SharpCapacity.unit_bound
#print axioms EMG.SharpCapacity.unit_bound

audit_group_5
#check EMG.SharpCapacity.scaled_bound
#print axioms EMG.SharpCapacity.scaled_bound
#check EMG.SharpCapacity.balance
#print axioms EMG.SharpCapacity.balance
#check EMG.SharpCapacity.unrestricted
#print axioms EMG.SharpCapacity.unrestricted
#check EMG.SharpCapacity.linearization
#print axioms EMG.SharpCapacity.linearization
#check EMG.SharpCapacity.linearization_decimal
#print axioms EMG.SharpCapacity.linearization_decimal

audit_group_5
#check EMG.SharpCapacity.retract
#print axioms EMG.SharpCapacity.retract
#check EMG.Sharp.strict_linearization
#print axioms EMG.Sharp.strict_linearization
#check EMG.Sharp.jordan
#print axioms EMG.Sharp.jordan
#check EMG.Sharp.jordan_unrestricted
#print axioms EMG.Sharp.jordan_unrestricted
#check EMG.Sharp.jordan_borel
#print axioms EMG.Sharp.jordan_borel

audit_group_5
#check EMG.SharpField.spectral_cost
#print axioms EMG.SharpField.spectral_cost
#check EMG.SharpField.bisector
#print axioms EMG.SharpField.bisector
#check EMG.SharpField.bloch_angle
#print axioms EMG.SharpField.bloch_angle
#check EMG.SharpField.zero_planes
#print axioms EMG.SharpField.zero_planes
#check EMG.SharpField.thirteen_axes
#print axioms EMG.SharpField.thirteen_axes

audit_group_5
#check EMG.SharpField.step_of_relation
#print axioms EMG.SharpField.step_of_relation
#check EMG.SharpField.Step.bound
#print axioms EMG.SharpField.Step.bound
#check EMG.SharpField.Step.relax
#print axioms EMG.SharpField.Step.relax
#check EMG.SharpField.Peak.up
#print axioms EMG.SharpField.Peak.up
#check EMG.SharpField.Peak.le
#print axioms EMG.SharpField.Peak.le

audit_group_5
#check EMG.SharpField.absorb
#print axioms EMG.SharpField.absorb
#check EMG.SharpField.two_angles
#print axioms EMG.SharpField.two_angles
#check EMG.SharpField.third
#print axioms EMG.SharpField.third
#check EMG.SharpField.Mirror.bound
#print axioms EMG.SharpField.Mirror.bound
#check EMG.SharpField.plane_test
#print axioms EMG.SharpField.plane_test

audit_group_5
#check EMG.SharpField.planes
#print axioms EMG.SharpField.planes
#check EMG.SharpField.anchors_eq
#print axioms EMG.SharpField.anchors_eq
#check EMG.SharpField.complexOddU
#print axioms EMG.SharpField.complexOddU
#check EMG.SharpField.complexOddB
#print axioms EMG.SharpField.complexOddB
#check EMG.SharpField.realRankU
#print axioms EMG.SharpField.realRankU

audit_group_5
#check EMG.SharpField.realRankB
#print axioms EMG.SharpField.realRankB
#check EMG.SharpField.complexRankU
#print axioms EMG.SharpField.complexRankU
#check EMG.SharpField.complexRankB
#print axioms EMG.SharpField.complexRankB
#check EMG.SharpField.realOddU
#print axioms EMG.SharpField.realOddU
#check EMG.SharpField.realOddB
#print axioms EMG.SharpField.realOddB

audit_group_5
#check EMG.SharpField.pair_bound
#print axioms EMG.SharpField.pair_bound
#check EMG.SharpField.full_bound
#print axioms EMG.SharpField.full_bound
#check EMG.SharpField.real_split
#print axioms EMG.SharpField.real_split
#check EMG.SharpField.sign_glue
#print axioms EMG.SharpField.sign_glue
#check EMG.SharpField.gluing_three
#print axioms EMG.SharpField.gluing_three

audit_group_5
#check EMG.SharpField.equal_pair
#print axioms EMG.SharpField.equal_pair
#check EMG.SharpField.complexC2U
#print axioms EMG.SharpField.complexC2U
#check EMG.SharpField.complexC3U
#print axioms EMG.SharpField.complexC3U
#check EMG.SharpField.complexC2B
#print axioms EMG.SharpField.complexC2B
#check EMG.SharpField.complexC3B
#print axioms EMG.SharpField.complexC3B

audit_group_5
#check EMG.SharpField.realC2U
#print axioms EMG.SharpField.realC2U
#check EMG.SharpField.realC3U
#print axioms EMG.SharpField.realC3U
#check EMG.SharpField.realC2B
#print axioms EMG.SharpField.realC2B
#check EMG.SharpField.realC3B
#print axioms EMG.SharpField.realC3B
#check EMG.SharpField.odd_relation
#print axioms EMG.SharpField.odd_relation

audit_group_5
#check EMG.SharpField.sign_average
#print axioms EMG.SharpField.sign_average
#check EMG.SharpField.bloch_relation
#print axioms EMG.SharpField.bloch_relation
#check EMG.SharpField.spectral_step
#print axioms EMG.SharpField.spectral_step
#check EMG.SharpField.direction_step
#print axioms EMG.SharpField.direction_step
#check EMG.SharpField.mirror_relation
#print axioms EMG.SharpField.mirror_relation

audit_group_5
#check EMG.SharpField.bridge
#print axioms EMG.SharpField.bridge
#check EMG.SharpField.chord_pos
#print axioms EMG.SharpField.chord_pos
#check EMG.SharpField.residual_direction
#print axioms EMG.SharpField.residual_direction
#check EMG.SharpField.projected_direction
#print axioms EMG.SharpField.projected_direction
#check EMG.SharpField.peak_exists
#print axioms EMG.SharpField.peak_exists

audit_group_5
#check EMG.Sharp.restrict
#print axioms EMG.Sharp.restrict
#check EMG.Sharp.theorem_of_bands
#print axioms EMG.Sharp.theorem_of_bands
#check EMG.Sharp.complex_unrestricted
#print axioms EMG.Sharp.complex_unrestricted
#check EMG.Sharp.complex_borel
#print axioms EMG.Sharp.complex_borel
#check EMG.Sharp.real_unrestricted
#print axioms EMG.Sharp.real_unrestricted

audit_group_5
#check EMG.Sharp.real_borel
#print axioms EMG.Sharp.real_borel
#check EMG.SharpScalar.predecessor
#print axioms EMG.SharpScalar.predecessor
#check EMG.SharpScalar.Profile.bottom
#print axioms EMG.SharpScalar.Profile.bottom
#check EMG.SharpScalar.Profile.slide
#print axioms EMG.SharpScalar.Profile.slide
#check EMG.SharpScalar.Profile.step
#print axioms EMG.SharpScalar.Profile.step

audit_group_5
#check EMG.SharpScalar.Profile.low
#print axioms EMG.SharpScalar.Profile.low
#check EMG.SharpScalar.pole
#print axioms EMG.SharpScalar.pole
#check EMG.SharpScalar.centered
#print axioms EMG.SharpScalar.centered
#check EMG.SharpScalar.oscillation
#print axioms EMG.SharpScalar.oscillation
#check EMG.SharpScalar.envelope
#print axioms EMG.SharpScalar.envelope

audit_group_5
#check EMG.SharpScalar.midpoint
#print axioms EMG.SharpScalar.midpoint
#check EMG.SharpScalar.pi_bound
#print axioms EMG.SharpScalar.pi_bound
#check EMG.SharpScalar.haar_variance
#print axioms EMG.SharpScalar.haar_variance
#check EMG.SharpScalar.haar_difference
#print axioms EMG.SharpScalar.haar_difference
#check EMG.SharpScalar.relation_of_fit
#print axioms EMG.SharpScalar.relation_of_fit

audit_group_5
#check EMG.SharpScalar.subtract
#print axioms EMG.SharpScalar.subtract
#check EMG.SharpScalar.borel_fit
#print axioms EMG.SharpScalar.borel_fit
#check EMG.SharpScalar.S_borel
#print axioms EMG.SharpScalar.S_borel
#check EMG.SharpScalar.S_unrestricted
#print axioms EMG.SharpScalar.S_unrestricted
#check EMG.SharpScalar.scalar_constants
#print axioms EMG.SharpScalar.scalar_constants

audit_group_5
#check EMG.SharpScalar.Sample.integrable
#print axioms EMG.SharpScalar.Sample.integrable
#check EMG.SharpScalar.Sample.bound
#print axioms EMG.SharpScalar.Sample.bound
#check EMG.SharpScalar.complex_marginals
#print axioms EMG.SharpScalar.complex_marginals
#check EMG.SharpScalar.density_variance
#print axioms EMG.SharpScalar.density_variance
#check EMG.SharpScalar.Density.center
#print axioms EMG.SharpScalar.Density.center

audit_group_5
#check EMG.SharpScalar.real_marginals
#print axioms EMG.SharpScalar.real_marginals
#check EMG.SharpScalar.restore
#print axioms EMG.SharpScalar.restore
#check EMG.SharpScalar.projection_frames
#print axioms EMG.SharpScalar.projection_frames
#check EMG.SharpScalar.projection_borel
#print axioms EMG.SharpScalar.projection_borel
#check EMG.SharpScalar.projection_unrestricted
#print axioms EMG.SharpScalar.projection_unrestricted

audit_group_5
#check EMG.SharpScalar.dirichlet_density
#print axioms EMG.SharpScalar.dirichlet_density
#check EMG.SignedRoot.coefficient_pos
#print axioms EMG.SignedRoot.coefficient_pos
#check EMG.SignedRoot.coefficient_le
#print axioms EMG.SignedRoot.coefficient_le
#check EMG.SignedRoot.derivative_square
#print axioms EMG.SignedRoot.derivative_square
#check EMG.SignedRoot.contribution
#print axioms EMG.SignedRoot.contribution

audit_group_5
#check EMG.SignedRoot.Block.lower
#print axioms EMG.SignedRoot.Block.lower
#check EMG.SignedRoot.TracePath.rate_bounds
#print axioms EMG.SignedRoot.TracePath.rate_bounds
#check EMG.SignedRoot.TracePath.estimate
#print axioms EMG.SignedRoot.TracePath.estimate
#check EMG.SignedRoot.mixed_kernel
#print axioms EMG.SignedRoot.mixed_kernel
#check EMG.SignedRoot.mixed_divided_difference
#print axioms EMG.SignedRoot.mixed_divided_difference

audit_group_5
#check EMG.SignedRoot.heat_pos
#print axioms EMG.SignedRoot.heat_pos
#check EMG.SignedRoot.heat_integrable
#print axioms EMG.SignedRoot.heat_integrable
#check EMG.SignedRoot.heat_total
#print axioms EMG.SignedRoot.heat_total
#check EMG.SignedRoot.Spectrum.profile_nonneg
#print axioms EMG.SignedRoot.Spectrum.profile_nonneg
#check EMG.SignedRoot.Spectrum.joint
#print axioms EMG.SignedRoot.Spectrum.joint

audit_group_5
#check EMG.SignedRoot.Spectrum.profile_integrable
#print axioms EMG.SignedRoot.Spectrum.profile_integrable
#check EMG.SignedRoot.Spectrum.profile_total
#print axioms EMG.SignedRoot.Spectrum.profile_total
#check EMG.SignedRoot.integrated_cs
#print axioms EMG.SignedRoot.integrated_cs
#check EMG.SignedRoot.factor_bound
#print axioms EMG.SignedRoot.factor_bound
#check EMG.SignedRoot.Model.modulus
#print axioms EMG.SignedRoot.Model.modulus

audit_group_5
#check EMG.SignedRoot.scalar_inverse
#print axioms EMG.SignedRoot.scalar_inverse
#check EMG.SignedRoot.scalar_mass
#print axioms EMG.SignedRoot.scalar_mass
#check EMG.SignedRoot.inverse_bound
#print axioms EMG.SignedRoot.inverse_bound
#check EMG.SignedRoot.scalar_modulus
#print axioms EMG.SignedRoot.scalar_modulus
#check EMG.SignedRoot.diagonal_modulus
#print axioms EMG.SignedRoot.diagonal_modulus

audit_group_5
#check EMG.SignedRoot.scalar_lower
#print axioms EMG.SignedRoot.scalar_lower
#check EMG.weight_sum
#print axioms EMG.weight_sum
#check EMG.weight_nonneg
#print axioms EMG.weight_nonneg
#check EMG.term_bound
#print axioms EMG.term_bound
#check EMG.lift_sum
#print axioms EMG.lift_sum

audit_group_5
#check EMG.lift_growth
#print axioms EMG.lift_growth
#check EMG.lift_proj
#print axioms EMG.lift_proj
#check EMG.lift_homog
#print axioms EMG.lift_homog
#check EMG.spectral_transfer
#print axioms EMG.spectral_transfer
#check EMG.dual_bound
#print axioms EMG.dual_bound

audit_group_5
#check EMG.fit_norm
#print axioms EMG.fit_norm
#check EMG.exact_unique
#print axioms EMG.exact_unique
#check EMG.Compression.factor_layer_cake
#print axioms EMG.Compression.factor_layer_cake
#check EMG.Compression.factorWeight_nonneg
#print axioms EMG.Compression.factorWeight_nonneg
#check EMG.Compression.factorTail_antitone
#print axioms EMG.Compression.factorTail_antitone

audit_group_5
#check EMG.Compression.factorTail_range
#print axioms EMG.Compression.factorTail_range
#check EMG.Compression.factorTail_support
#print axioms EMG.Compression.factorTail_support
#check EMG.Compression.factorTail_mean
#print axioms EMG.Compression.factorTail_mean
#check EMG.Compression.factorTail_corr
#print axioms EMG.Compression.factorTail_corr
#check EMG.Compression.factor_mean
#print axioms EMG.Compression.factor_mean

audit_group_5
#check EMG.Compression.factor_correlation
#print axioms EMG.Compression.factor_correlation
#check EMG.Compression.factor_momentLaw
#print axioms EMG.Compression.factor_momentLaw
#check EMG.Compression.factor_variance
#print axioms EMG.Compression.factor_variance
#check EMG.Compression.factor_mesh
#print axioms EMG.Compression.factor_mesh
#check EMG.Compression.factor_mesh_of_data
#print axioms EMG.Compression.factor_mesh_of_data

audit_group_5
#check EMG.Compression.factor_probability
#print axioms EMG.Compression.factor_probability
#check EMG.Compression.factor_energy_nonneg
#print axioms EMG.Compression.factor_energy_nonneg
#check EMG.Compression.factor_defect_integral
#print axioms EMG.Compression.factor_defect_integral
#check EMG.Compression.factor_data_of_traces
#print axioms EMG.Compression.factor_data_of_traces
#check EMG.Compression.factor_corner_trace
#print axioms EMG.Compression.factor_corner_trace

audit_group_5
#check EMG.Compression.factor_trace_split
#print axioms EMG.Compression.factor_trace_split
#check EMG.Compression.factor_corner_defect
#print axioms EMG.Compression.factor_corner_defect
#check EMG.Compression.factor_cross_symm
#print axioms EMG.Compression.factor_cross_symm
#check EMG.Compression.factor_data_of_corners
#print axioms EMG.Compression.factor_data_of_corners
#check EMG.Compression.factorTail_interval
#print axioms EMG.Compression.factorTail_interval

audit_group_5
#check EMG.Compression.factorMesh_split
#print axioms EMG.Compression.factorMesh_split
#check EMG.Compression.factor_compression
#print axioms EMG.Compression.factor_compression
#check EMG.Compression.tailMesh_eq_Ico
#print axioms EMG.Compression.tailMesh_eq_Ico
#check EMG.Compression.factor_child_grid
#print axioms EMG.Compression.factor_child_grid
#check EMG.Jordan.Spin.borelCharge
#print axioms EMG.Jordan.Spin.borelCharge

audit_group_5
#check EMG.Jordan.Spin.sharpLower
#print axioms EMG.Jordan.Spin.sharpLower
#check EMG.Jordan.Spin.sharpUpper
#print axioms EMG.Jordan.Spin.sharpUpper
#check EMG.Sync.mass
#print axioms EMG.Sync.mass
#check EMG.Sync.flatten
#print axioms EMG.Sync.flatten
#check EMG.Sync.resultant
#print axioms EMG.Sync.resultant

audit_group_5
#check EMG.Sync.cost
#print axioms EMG.Sync.cost
#check EMG.Sync.terminal
#print axioms EMG.Sync.terminal
#check EMG.Sync.iterate
#print axioms EMG.Sync.iterate
#check EMG.Sync.children_mass
#print axioms EMG.Sync.children_mass
#check EMG.Sync.children_vec
#print axioms EMG.Sync.children_vec

audit_group_5
#check EMG.Sync.children_value
#print axioms EMG.Sync.children_value
#check EMG.Sync.children_potential
#print axioms EMG.Sync.children_potential
#check EMG.Sync.common
#print axioms EMG.Sync.common
#check EMG.Sync.plan_of_trials
#print axioms EMG.Sync.plan_of_trials
#check EMG.Sync.mesh_of_schedule
#print axioms EMG.Sync.mesh_of_schedule

audit_group_5
#check EMG.Tail.doubling
#print axioms EMG.Tail.doubling
#check EMG.Tail.turn
#print axioms EMG.Tail.turn
#check EMG.Tail.step
#print axioms EMG.Tail.step
#check EMG.Tail.fold_digit
#print axioms EMG.Tail.fold_digit
#check EMG.Tail.Band.residual_flip
#print axioms EMG.Tail.Band.residual_flip

audit_group_5
#check EMG.Tail.Band.Lower.one_sided
#print axioms EMG.Tail.Band.Lower.one_sided
#check EMG.Tail.Band.Join.error
#print axioms EMG.Tail.Band.Join.error
#check EMG.Tail.Band.Join.lower
#print axioms EMG.Tail.Band.Join.lower
#check EMG.Tail.Band.two_bands
#print axioms EMG.Tail.Band.two_bands
#check EMG.Tail.Band.three_bands
#print axioms EMG.Tail.Band.three_bands

audit_group_5
#check EMG.Tail.binaryStart
#print axioms EMG.Tail.binaryStart
#check EMG.Tail.binaryScore_bound
#print axioms EMG.Tail.binaryScore_bound
#check EMG.Tail.binaryScore_step
#print axioms EMG.Tail.binaryScore_step
#check EMG.Tail.layers
#print axioms EMG.Tail.layers
#check EMG.Tail.diagonal
#print axioms EMG.Tail.diagonal

audit_group_5
#check EMG.Tail.Blocks.union
#print axioms EMG.Tail.Blocks.union
#check EMG.Tail.blocks282
#print axioms EMG.Tail.blocks282
#check EMG.Tail.common_diagonal
#print axioms EMG.Tail.common_diagonal
#check EMG.Tail.Band.budget_le
#print axioms EMG.Tail.Band.budget_le
#check EMG.Tail.Band.single_budget
#print axioms EMG.Tail.Band.single_budget

audit_group_5
#check EMG.Tail.Band.pair_budget
#print axioms EMG.Tail.Band.pair_budget
#check EMG.Tail.Band.triple_budget
#print axioms EMG.Tail.Band.triple_budget
#check EMG.Tail.lift_pair
#print axioms EMG.Tail.lift_pair
#check EMG.Tail.signed_grid
#print axioms EMG.Tail.signed_grid
#check EMG.Tail.even92
#print axioms EMG.Tail.even92

audit_group_5
#check EMG.Tail.merge_bound
#print axioms EMG.Tail.merge_bound
#check EMG.Tail.union_bound
#print axioms EMG.Tail.union_bound
#check EMG.Tail.even282
#print axioms EMG.Tail.even282
#check EMG.Tail.half_fit
#print axioms EMG.Tail.half_fit
#check EMG.Tail.rectangle
#print axioms EMG.Tail.rectangle

audit_group_5
#check EMG.Tail.double_odd_fit
#print axioms EMG.Tail.double_odd_fit
#check EMG.Tail.capacity
#print axioms EMG.Tail.capacity
#check EMG.Tail.retract
#print axioms EMG.Tail.retract
#check EMG.Tail.lower_zero
#print axioms EMG.Tail.lower_zero
#check EMG.Tail.lower_bound
#print axioms EMG.Tail.lower_bound

audit_group_5
#check EMG.Tail.lower_vertex
#print axioms EMG.Tail.lower_vertex
#check EMG.Tail.tests
#print axioms EMG.Tail.tests
#check EMG.Tail.gram_polynomial
#print axioms EMG.Tail.gram_polynomial
#check EMG.Tail.ordered_gram
#print axioms EMG.Tail.ordered_gram
#check EMG.Tail.column_gram
#print axioms EMG.Tail.column_gram

audit_group_5
#check EMG.Tail.transfer_gram
#print axioms EMG.Tail.transfer_gram
#check EMG.Tail.orthogonal_column
#print axioms EMG.Tail.orthogonal_column
#check EMG.Tail.rectangle_entry
#print axioms EMG.Tail.rectangle_entry
#check EMG.Tail.compressed_gram
#print axioms EMG.Tail.compressed_gram
#check EMG.Tail.range_projection
#print axioms EMG.Tail.range_projection

audit_group_5
#check EMG.Tail.kernel_symmetry
#print axioms EMG.Tail.kernel_symmetry
#check EMG.Tail.kernel_compression
#print axioms EMG.Tail.kernel_compression
#check EMG.Tail.common_column
#print axioms EMG.Tail.common_column
#check EMG.Tail.local_cost
#print axioms EMG.Tail.local_cost
#check EMG.Tail.table_step
#print axioms EMG.Tail.table_step

audit_group_5
#check EMG.Tail.seven_local
#print axioms EMG.Tail.seven_local
#check EMG.Tail.seven_147
#print axioms EMG.Tail.seven_147
#check EMG.Tail.mesh
#print axioms EMG.Tail.mesh
#check EMG.Tail.odd_data
#print axioms EMG.Tail.odd_data
#check EMG.Tail.values
#print axioms EMG.Tail.values

audit_group_5
#check EMG.Tail.reversal
#print axioms EMG.Tail.reversal
#check EMG.Tail.recover_entry
#print axioms EMG.Tail.recover_entry
#check EMG.Tail.rectangle_of_transport
#print axioms EMG.Tail.rectangle_of_transport
#check EMG.Tail.gap96_pos
#print axioms EMG.Tail.gap96_pos
#check EMG.Tail.capacity96
#print axioms EMG.Tail.capacity96

audit_group_5
#check EMG.Tail.expanders96
#print axioms EMG.Tail.expanders96
#check EMG.Tail.incidence
#print axioms EMG.Tail.incidence
#check EMG.Tail.support96
#print axioms EMG.Tail.support96
#check EMG.Tail.flows_of_transport
#print axioms EMG.Tail.flows_of_transport
#check EMG.Tail.exchange
#print axioms EMG.Tail.exchange

audit_group_5
#check EMG.Tail.cancellation
#print axioms EMG.Tail.cancellation
#check EMG.Tail.diameter
#print axioms EMG.Tail.diameter
#check EMG.Tail.center_neg
#print axioms EMG.Tail.center_neg
#check EMG.Tail.center_zero
#print axioms EMG.Tail.center_zero
#check EMG.Tail.upper_le
#print axioms EMG.Tail.upper_le

audit_group_5
#check EMG.Tail.le_upper
#print axioms EMG.Tail.le_upper
#check EMG.Tail.center_error
#print axioms EMG.Tail.center_error
#check EMG.Tail.rescale
#print axioms EMG.Tail.rescale
#check EMG.Tail.descend
#print axioms EMG.Tail.descend
#check EMG.Tail.last_pair
#print axioms EMG.Tail.last_pair

audit_group_5
#check EMG.Tail.signed
#print axioms EMG.Tail.signed
#check EMG.Tail.signed_binary
#print axioms EMG.Tail.signed_binary
#check EMG.Tail.disjoint_sum
#print axioms EMG.Tail.disjoint_sum
#check EMG.Tail.mesh_sum
#print axioms EMG.Tail.mesh_sum
#check EMG.Tail.Round.estimate
#print axioms EMG.Tail.Round.estimate

audit_group_5
#check EMG.Tail.seven_tables
#print axioms EMG.Tail.seven_tables
#check EMG.Tail.avg_unit
#print axioms EMG.Tail.avg_unit
#check EMG.Tail.pair_tree
#print axioms EMG.Tail.pair_tree
#check EMG.Tail.double_tree
#print axioms EMG.Tail.double_tree
#check EMG.Tail.leaves
#print axioms EMG.Tail.leaves

audit_group_5
#check EMG.Tail.vertex
#print axioms EMG.Tail.vertex
#check EffectiveMackeyGleason.TerminalMix.mean_support
#print axioms EffectiveMackeyGleason.TerminalMix.mean_support
#check EffectiveMackeyGleason.TerminalMix.coeff_mem
#print axioms EffectiveMackeyGleason.TerminalMix.coeff_mem
#check EffectiveMackeyGleason.TerminalMix.match_error
#print axioms EffectiveMackeyGleason.TerminalMix.match_error
#check EffectiveMackeyGleason.TerminalMix.matched_integral
#print axioms EffectiveMackeyGleason.TerminalMix.matched_integral

audit_group_5
#check EffectiveMackeyGleason.TerminalMix.matched_grid
#print axioms EffectiveMackeyGleason.TerminalMix.matched_grid
#check EffectiveMackeyGleason.TerminalMix.mix_bound
#print axioms EffectiveMackeyGleason.TerminalMix.mix_bound
#check EffectiveMackeyGleason.TerminalMix.alpha_mem
#print axioms EffectiveMackeyGleason.TerminalMix.alpha_mem
#check EffectiveMackeyGleason.TerminalMix.penultimate
#print axioms EffectiveMackeyGleason.TerminalMix.penultimate
#check EffectiveMackeyGleason.TerminalMix.last
#print axioms EffectiveMackeyGleason.TerminalMix.last

audit_group_5
#check EffectiveMackeyGleason.TerminalMix.variance_profile
#print axioms EffectiveMackeyGleason.TerminalMix.variance_profile
#check EffectiveMackeyGleason.TerminalMix.uniform_cap
#print axioms EffectiveMackeyGleason.TerminalMix.uniform_cap
#check EffectiveMackeyGleason.TerminalMix.pure_absorption
#print axioms EffectiveMackeyGleason.TerminalMix.pure_absorption
#check EffectiveMackeyGleason.TerminalMix.joint_absorption
#print axioms EffectiveMackeyGleason.TerminalMix.joint_absorption
#check EffectiveMackeyGleason.TerminalMix.absorption_strict
#print axioms EffectiveMackeyGleason.TerminalMix.absorption_strict

audit_group_5
#check EffectiveMackeyGleason.TerminalMix.f_mono
#print axioms EffectiveMackeyGleason.TerminalMix.f_mono
#check EffectiveMackeyGleason.TerminalMix.f_lipschitz
#print axioms EffectiveMackeyGleason.TerminalMix.f_lipschitz
#check EffectiveMackeyGleason.TerminalMix.f_concave
#print axioms EffectiveMackeyGleason.TerminalMix.f_concave
#check EffectiveMackeyGleason.TerminalMix.block_factors
#print axioms EffectiveMackeyGleason.TerminalMix.block_factors
#check EffectiveMackeyGleason.TerminalMix.right_grid
#print axioms EffectiveMackeyGleason.TerminalMix.right_grid

audit_group_5
#check EffectiveMackeyGleason.TerminalMix.profile_mem
#print axioms EffectiveMackeyGleason.TerminalMix.profile_mem
#check EffectiveMackeyGleason.TerminalMix.profile_mono
#print axioms EffectiveMackeyGleason.TerminalMix.profile_mono
#check EffectiveMackeyGleason.TerminalMix.profile_symm
#print axioms EffectiveMackeyGleason.TerminalMix.profile_symm
#check EffectiveMackeyGleason.TerminalMix.profile_grid
#print axioms EffectiveMackeyGleason.TerminalMix.profile_grid
#check EffectiveMackeyGleason.TerminalMix.profile_integrable
#print axioms EffectiveMackeyGleason.TerminalMix.profile_integrable

audit_group_5
#check EffectiveMackeyGleason.TerminalMix.profile_zero
#print axioms EffectiveMackeyGleason.TerminalMix.profile_zero
#check EffectiveMackeyGleason.TerminalMix.y_integrable
#print axioms EffectiveMackeyGleason.TerminalMix.y_integrable
#check EffectiveMackeyGleason.TerminalMix.kernel_norm
#print axioms EffectiveMackeyGleason.TerminalMix.kernel_norm
#check EffectiveMackeyGleason.TerminalMix.cauchy_support
#print axioms EffectiveMackeyGleason.TerminalMix.cauchy_support
#check EffectiveMackeyGleason.TerminalMix.mean_cauchy
#print axioms EffectiveMackeyGleason.TerminalMix.mean_cauchy

audit_group_5
#check EffectiveMackeyGleason.TerminalMix.mean_defect
#print axioms EffectiveMackeyGleason.TerminalMix.mean_defect
#check EffectiveMackeyGleason.TerminalMix.integral_support
#print axioms EffectiveMackeyGleason.TerminalMix.integral_support
#check EffectiveMackeyGleason.TerminalMix.y_mem
#print axioms EffectiveMackeyGleason.TerminalMix.y_mem
#check EffectiveMackeyGleason.TerminalMix.step_support
#print axioms EffectiveMackeyGleason.TerminalMix.step_support
#check EffectiveMackeyGleason.TerminalMix.step_slope
#print axioms EffectiveMackeyGleason.TerminalMix.step_slope

audit_group_5
#check EffectiveMackeyGleason.TerminalMix.step_mem
#print axioms EffectiveMackeyGleason.TerminalMix.step_mem
#check EffectiveMackeyGleason.TerminalMix.polynomial_bound
#print axioms EffectiveMackeyGleason.TerminalMix.polynomial_bound
#check EffectiveMackeyGleason.TerminalMix.strict_bound
#print axioms EffectiveMackeyGleason.TerminalMix.strict_bound
#check EffectiveMackeyGleason.TerminalMix.bound
#print axioms EffectiveMackeyGleason.TerminalMix.bound
#check EffectiveMackeyGleason.TerminalMix.variance_identity
#print axioms EffectiveMackeyGleason.TerminalMix.variance_identity

audit_group_5
#check EffectiveMackeyGleason.TerminalMix.variance_average
#print axioms EffectiveMackeyGleason.TerminalMix.variance_average
#check EffectiveMackeyGleason.TerminalMix.variance_cauchy
#print axioms EffectiveMackeyGleason.TerminalMix.variance_cauchy
#check EffectiveMackeyGleason.TerminalMix.variance_defect
#print axioms EffectiveMackeyGleason.TerminalMix.variance_defect
#check EffectiveMackeyGleason.TerminalMix.variance_matching
#print axioms EffectiveMackeyGleason.TerminalMix.variance_matching
#check EffectiveMackeyGleason.TerminalMix.variance_cap
#print axioms EffectiveMackeyGleason.TerminalMix.variance_cap

audit_group_5
#check EMG.ThreeByThree.lines
#print axioms EMG.ThreeByThree.lines
#check EMG.ThreeByThree.promote
#print axioms EMG.ThreeByThree.promote
#check EMG.ThreeByThree.unrestricted
#print axioms EMG.ThreeByThree.unrestricted
#check EMG.ThreeByThree.local_borel
#print axioms EMG.ThreeByThree.local_borel
#check EMG.TightCharge.rational
#print axioms EMG.TightCharge.rational

audit_group_5
#check EMG.TightCharge.real_relation
#print axioms EMG.TightCharge.real_relation
#check EMG.TightCharge.relation
#print axioms EMG.TightCharge.relation
#check EMG.TightCharge.correction
#print axioms EMG.TightCharge.correction
#check EMG.TightCharge.sharp_charge
#print axioms EMG.TightCharge.sharp_charge
#check EMG.TightCharge.fit
#print axioms EMG.TightCharge.fit

audit_group_5
#check EMG.TightCharge.clopen_fit
#print axioms EMG.TightCharge.clopen_fit
#check EMG.TightCharge.Balanced.natural
#print axioms EMG.TightCharge.Balanced.natural
#check EMG.TightCharge.Balanced.integer
#print axioms EMG.TightCharge.Balanced.integer
#check EMG.TightCharge.Balanced.rational_bound
#print axioms EMG.TightCharge.Balanced.rational_bound
#check EMG.TightCharge.Balanced.real_bound
#print axioms EMG.TightCharge.Balanced.real_bound

audit_group_5
#check EMG.TightCharge.Balanced.linear_fit
#print axioms EMG.TightCharge.Balanced.linear_fit
#check EMG.TightCharge.Balanced.correction
#print axioms EMG.TightCharge.Balanced.correction
#check EMG.TightCharge.Balanced.relation
#print axioms EMG.TightCharge.Balanced.relation
#check EMG.TightCharge.Balanced.fit
#print axioms EMG.TightCharge.Balanced.fit
#check EMG.TightCharge.divergence
#print axioms EMG.TightCharge.divergence

audit_group_5
#check EMG.TightCharge.cut_bound
#print axioms EMG.TightCharge.cut_bound
#check EMG.TightCharge.orient
#print axioms EMG.TightCharge.orient
#check EMG.TightCharge.Mixed.direct
#print axioms EMG.TightCharge.Mixed.direct
#check EMG.TightCharge.route
#print axioms EMG.TightCharge.route
#check EMG.TightCharge.left_cost
#print axioms EMG.TightCharge.left_cost

audit_group_5
#check EMG.TightCharge.right_cost
#print axioms EMG.TightCharge.right_cost
#check EMG.TightCharge.ports
#print axioms EMG.TightCharge.ports
#check EMG.TightCharge.routed
#print axioms EMG.TightCharge.routed
#check EMG.TightCharge.integer_budget
#print axioms EMG.TightCharge.integer_budget
#check EMG.TightCharge.balanced_lists
#print axioms EMG.TightCharge.balanced_lists

audit_group_5
#check EMG.TightCharge.integer_lists
#print axioms EMG.TightCharge.integer_lists
#check EMG.TightCharge.repeated
#print axioms EMG.TightCharge.repeated
#check EMG.TightCharge.signed
#print axioms EMG.TightCharge.signed
#check EMG.TightField.Branch.real_account
#print axioms EMG.TightField.Branch.real_account
#check EMG.TightField.Branch.complex_account
#print axioms EMG.TightField.Branch.complex_account

audit_group_5
#check EMG.TightField.planes
#print axioms EMG.TightField.planes
#check EMG.TightField.bloch_peak
#print axioms EMG.TightField.bloch_peak
#check EMG.TightField.rank_peak
#print axioms EMG.TightField.rank_peak
#check EMG.TightField.plane_peak
#print axioms EMG.TightField.plane_peak
#check EMG.TightField.pair_bound
#print axioms EMG.TightField.pair_bound

audit_group_5
#check EMG.TightField.full_bound
#print axioms EMG.TightField.full_bound
#check EMG.TightField.equal_pair
#print axioms EMG.TightField.equal_pair
#check EMG.TightField.Join.bound
#print axioms EMG.TightField.Join.bound
#check EMG.TightField.Diag.bound
#print axioms EMG.TightField.Diag.bound
#check EMG.TightField.EqualLine.bound
#print axioms EMG.TightField.EqualLine.bound

audit_group_5
#check EMG.TightField.triple_of_copy
#print axioms EMG.TightField.triple_of_copy
#check EMG.TightField.Triple.bound
#print axioms EMG.TightField.Triple.bound
#check EMG.TightField.Anchor.bound
#print axioms EMG.TightField.Anchor.bound
#check EMG.TightField.Merge.bound
#print axioms EMG.TightField.Merge.bound
#check EMG.TightField.Axis.bound
#print axioms EMG.TightField.Axis.bound

audit_group_5
#check EMG.TightField.coordinates
#print axioms EMG.TightField.coordinates
#check EMG.TightField.sorted
#print axioms EMG.TightField.sorted
#check EMG.TightField.polarity_abs
#print axioms EMG.TightField.polarity_abs
#check EMG.TightField.polarity_mul
#print axioms EMG.TightField.polarity_mul
#check EMG.TightField.six_axes
#print axioms EMG.TightField.six_axes

audit_group_5
#check EMG.TightField.mask
#print axioms EMG.TightField.mask
#check EMG.TightField.anchor_choice
#print axioms EMG.TightField.anchor_choice
#check EMG.TightField.six_axis_steps
#print axioms EMG.TightField.six_axis_steps
#check EMG.TightField.thirteen_axis_steps
#print axioms EMG.TightField.thirteen_axis_steps
#check EMG.TightField.Frame.data
#print axioms EMG.TightField.Frame.data

audit_group_5
#check EMG.TightField.assemble_diag
#print axioms EMG.TightField.assemble_diag
#check EMG.TightField.calibrate
#print axioms EMG.TightField.calibrate
#check EMG.TightField.calibration
#print axioms EMG.TightField.calibration
#check EMG.TightField.residual_data
#print axioms EMG.TightField.residual_data
#check EMG.TightField.positive_bound
#print axioms EMG.TightField.positive_bound

audit_group_5
#check EMG.TightField.real_fit
#print axioms EMG.TightField.real_fit
#check EMG.TightField.Phase.compare
#print axioms EMG.TightField.Phase.compare
#check EMG.TightField.Phase.bound
#print axioms EMG.TightField.Phase.bound
#check EMG.TightField.complex_fit
#print axioms EMG.TightField.complex_fit
#check EMG.TightField.common_normal
#print axioms EMG.TightField.common_normal

audit_group_5
#check EMG.TightField.field_bridge
#print axioms EMG.TightField.field_bridge
#check EMG.TightField.field_direction
#print axioms EMG.TightField.field_direction
#check EMG.TightField.bloch_step
#print axioms EMG.TightField.bloch_step
#check EMG.TightField.bloch_steps
#print axioms EMG.TightField.bloch_steps
#check EMG.TightField.shear
#print axioms EMG.TightField.shear

audit_group_5
#check EMG.TightField.normalized_line
#print axioms EMG.TightField.normalized_line
#check EMG.TightField.spectral_lines
#print axioms EMG.TightField.spectral_lines
#check EMG.TightField.real_step
#print axioms EMG.TightField.real_step
#check EMG.TightField.rank_steps
#print axioms EMG.TightField.rank_steps
#check EMG.TightField.rank_bound
#print axioms EMG.TightField.rank_bound

audit_group_5
#check EMG.TightField.bloch_bound
#print axioms EMG.TightField.bloch_bound
#check EMG.TightField.PairSplit.bound
#print axioms EMG.TightField.PairSplit.bound
#check EMG.TightField.RankSplit.bound
#print axioms EMG.TightField.RankSplit.bound
#check EMG.TightField.Symmetry.bound
#print axioms EMG.TightField.Symmetry.bound
#check EMG.TightField.reflected_bound
#print axioms EMG.TightField.reflected_bound

audit_group_5
#check EMG.Tower.tensor_mul
#print axioms EMG.Tower.tensor_mul
#check EMG.Tower.tensor_star
#print axioms EMG.Tower.tensor_star
#check EMG.Tower.tensor_one
#print axioms EMG.Tower.tensor_one
#check EMG.Tower.faithful
#print axioms EMG.Tower.faithful
#check EMG.Tower.nested
#print axioms EMG.Tower.nested

audit_group_5
#check EMG.Tower.real_map
#print axioms EMG.Tower.real_map
#check EMG.Tower.projection_norm
#print axioms EMG.Tower.projection_norm
#check EMG.Tower.atom_sum
#print axioms EMG.Tower.atom_sum
#check EMG.Tower.atom_subset
#print axioms EMG.Tower.atom_subset
#check EMG.Tower.atom_proj
#print axioms EMG.Tower.atom_proj

audit_group_5
#check EMG.Tower.diagonalize
#print axioms EMG.Tower.diagonalize
#check EMG.Tower.points_space
#print axioms EMG.Tower.points_space
#check EMG.Tower.spectral
#print axioms EMG.Tower.spectral
#check EMG.Tower.dense
#print axioms EMG.Tower.dense
#check EMG.Tower.fit_cofinal
#print axioms EMG.Tower.fit_cofinal

audit_group_5
#check EMG.Tower.fit
#print axioms EMG.Tower.fit
#check EMG.Tower.units_sum
#print axioms EMG.Tower.units_sum
#check EMG.Tower.units_trace
#print axioms EMG.Tower.units_trace
#check EMG.Tower.hermitian_trace
#print axioms EMG.Tower.hermitian_trace
#check EMG.Tower.dyadic
#print axioms EMG.Tower.dyadic

audit_group_5
#check EMG.Tower.third_distance
#print axioms EMG.Tower.third_distance
#check EMG.Tower.step_injective
#print axioms EMG.Tower.step_injective
#check EMG.Tower.step_trace
#print axioms EMG.Tower.step_trace
#check EMG.TracialCut.cycle
#print axioms EMG.TracialCut.cycle
#check EMG.TracialCut.symmetric
#print axioms EMG.TracialCut.symmetric

audit_group_5
#check EMG.TracialCut.block
#print axioms EMG.TracialCut.block
#check EMG.TracialCut.complement
#print axioms EMG.TracialCut.complement
#check EMG.TracialCut.energy_nonneg
#print axioms EMG.TracialCut.energy_nonneg
#check EMG.TracialCut.symmetry
#print axioms EMG.TracialCut.symmetry
#check EMG.TracialCut.unit_score
#print axioms EMG.TracialCut.unit_score

audit_group_5
#check EMG.TracialCut.projection_score
#print axioms EMG.TracialCut.projection_score
#check EMG.TracialCut.inclusion
#print axioms EMG.TracialCut.inclusion
#check EMG.TracialCut.cover_bound
#print axioms EMG.TracialCut.cover_bound
#check EMG.Operator.zero_left
#print axioms EMG.Operator.zero_left
#check EMG.Operator.quotient_bound
#print axioms EMG.Operator.quotient_bound

audit_group_5
#check EMG.Operator.pair_continuity
#print axioms EMG.Operator.pair_continuity
#check EMG.Ledger.node_decay
#print axioms EMG.Ledger.node_decay
#check EMG.Ledger.evaluate
#print axioms EMG.Ledger.evaluate
#check EMG.Ledger.evaluate_fixed
#print axioms EMG.Ledger.evaluate_fixed
#check EMG.Ledger.finite_tree
#print axioms EMG.Ledger.finite_tree

audit_group_5
#check EMG.Cascade.weight_pos
#print axioms EMG.Cascade.weight_pos
#check EMG.Cascade.start
#print axioms EMG.Cascade.start
#check EMG.Cascade.finish
#print axioms EMG.Cascade.finish
#check EMG.Cascade.expected
#print axioms EMG.Cascade.expected
#check EMG.Cascade.select
#print axioms EMG.Cascade.select

audit_group_5
#check EMG.MatrixTransport.complex_uniform
#print axioms EMG.MatrixTransport.complex_uniform
#check EMG.MatrixTransport.real_uniform
#print axioms EMG.MatrixTransport.real_uniform
#check EMG.MatrixTransport.uniform_constant
#print axioms EMG.MatrixTransport.uniform_constant
#check EMG.Cascade.path
#print axioms EMG.Cascade.path
#check EMG.Cascade.flexible
#print axioms EMG.Cascade.flexible

audit_group_5
#check EMG.Cascade.recursion
#print axioms EMG.Cascade.recursion
#check EMG.Cascade.absorption
#print axioms EMG.Cascade.absorption
#check EMG.UnitaryTransport.changeBasis_apply
#print axioms EMG.UnitaryTransport.changeBasis_apply
#check EMG.UnitaryTransport.orthogonal_pair
#print axioms EMG.UnitaryTransport.orthogonal_pair
#check EMG.UnitaryTransport.decompose
#print axioms EMG.UnitaryTransport.decompose

audit_group_3
#check EMG.UnitaryTransport.residual_length
#print axioms EMG.UnitaryTransport.residual_length
#check EMG.UnitaryTransport.exact_pair
#print axioms EMG.UnitaryTransport.exact_pair
#check EMG.UnitaryTransport.transport
#print axioms EMG.UnitaryTransport.transport
