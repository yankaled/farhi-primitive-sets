import Paper

/-! Print the mathematical claims and all analytic assumptions before the trust audit. -/

#print Farhi.Paper.Chain.μ
#print Farhi.Paper.Chain.Model
#print Farhi.Paper.Laws
#print Farhi.Paper.FluxLimit
#print Farhi.Paper.Binary.F
#print Farhi.Paper.Binary.E
#print Farhi.Paper.Binary.G
#print Farhi.Paper.Binary.adjusted
#print Farhi.Paper.Binary.B
#print Farhi.Paper.Odd.d
#print Farhi.Paper.Odd.tail
#print Farhi.Paper.Jlaw
#print Farhi.Paper.actual
#print Farhi.Paper.b
#print Farhi.Paper.γ
#print Farhi.Paper.So
#print Farhi.Paper.Cstar
#print Farhi.Paper.betaStar
#print Farhi.Paper.shift
#print Farhi.Paper.L
#print Farhi.Paper.Y
#print Farhi.Paper.W
#print Farhi.Paper.value
#print Farhi.Paper.strictTail
#print Farhi.Paper.sharpTail
#print Farhi.Paper.test
#print Farhi.Paper.normalized
#print Farhi.Paper.profile
#print Farhi.Paper.truncated
#print Farhi.Paper.LocalEstimate
#print Farhi.Paper.ScalarEstimate
#print Farhi.Paper.UpperInput
#print Farhi.Paper.AbelInput
#print Farhi.Paper.Remainders
#print Farhi.Paper.BoundaryInput
#print Farhi.Paper.P
#print Farhi.Paper.P2
#print Farhi.Paper.Layers.coef
#print Farhi.Paper.Layers.jetPlain
#print Farhi.Paper.Layers.jetWeight
#print Farhi.Paper.TransferInput
#print Farhi.Paper.Theorem2
#print Farhi.Paper.WeightedCorollary3
#print Farhi.Paper.Theorem14
#print Farhi.Paper.Theorem15
#check Farhi.Paper.Chain.proposition_chain
#check Farhi.Paper.Chain.translated_via_chain
#check Farhi.Paper.lemma9
#check Farhi.Paper.positive_product
#check Farhi.Paper.Binary.binary_law
#check Farhi.Paper.actual_exit
#check Farhi.Paper.Binary.F_equation
#check Farhi.Paper.Binary.E_lower
#check Farhi.Paper.Binary.cancellation
#check Farhi.Paper.moment_zero
#check Farhi.Paper.moment_one
#check Farhi.Paper.Odd.rec_all
#check Farhi.Paper.Odd.gain
#check Farhi.Paper.Odd.excess
#check Farhi.Paper.law_limit
#check Farhi.Paper.W_summable
#check Farhi.Paper.integrated
#check Farhi.Paper.upper_reduction
#check Farhi.Paper.abel_obstruction
#check Farhi.Paper.last_cancellation
#check Farhi.Paper.Layers.log_over_square
#check Farhi.Paper.Layers.square_log_over_linear
#check Farhi.Paper.Layers.layers_of_transfer
#check Farhi.Paper.claim2
#check Farhi.Paper.claim14
#check Farhi.Paper.claim15
#check Farhi.Paper.finite_witness
#check Farhi.V_le_inv
#check Farhi.inv_le_U
#check Farhi.Transform.even
#check Farhi.Transform.odd
#check Farhi.Transform.possible
#check Farhi.Transform.forced

/- Every public theorem and lemma declared under Paper/. -/

#print axioms Farhi.Paper.abel_obstruction
#print axioms Farhi.Paper.pole_diverges
#print axioms Farhi.Paper.Chain.segment
#print axioms Farhi.Paper.Chain.pieces
#print axioms Farhi.Paper.Chain.divisibility
#print axioms Farhi.Paper.Chain.root_prime
#print axioms Farhi.Paper.Chain.root_divides
#print axioms Farhi.Paper.Chain.cut
#print axioms Farhi.Paper.Chain.upper_at_or_below
#print axioms Farhi.Paper.Chain.upper_above
#print axioms Farhi.Paper.Chain.sharp_of_chain
#print axioms Farhi.Paper.Chain.translated_via_chain
#print axioms Farhi.Paper.Binary.B_pos
#print axioms Farhi.Paper.Binary.B_le_one
#print axioms Farhi.Paper.Binary.B_step
#print axioms Farhi.Paper.Binary.binary_law
#print axioms Farhi.Paper.Binary.exit_law
#print axioms Farhi.Paper.Binary.F_pos
#print axioms Farhi.Paper.Binary.F_anti
#print axioms Farhi.Paper.Binary.F_smooth
#print axioms Farhi.Paper.Binary.B_ac
#print axioms Farhi.Paper.R_top
#print axioms Farhi.Paper.last_cancellation
#print axioms Farhi.Paper.claim2
#print axioms Farhi.Paper.claim14
#print axioms Farhi.Paper.claim15
#print axioms Farhi.Paper.finite_witness
#print axioms Farhi.Paper.Binary.E_min
#print axioms Farhi.Paper.Binary.G_id
#print axioms Farhi.Paper.Binary.log_line
#print axioms Farhi.Paper.Binary.G_small
#print axioms Farhi.Paper.Binary.G_large
#print axioms Farhi.Paper.Binary.compare
#print axioms Farhi.Paper.main_of_inputs
#print axioms Farhi.Paper.next_of_inputs
#print axioms Farhi.Paper.shift_pos
#print axioms Farhi.Paper.b_pos
#print axioms Farhi.Paper.constants
#print axioms Farhi.Paper.abel_coefficient
#print axioms Farhi.Paper.p3
#print axioms Farhi.Paper.term_bounds
#print axioms Farhi.Paper.So_summable
#print axioms Farhi.Paper.Odd.majorants
#print axioms Farhi.Paper.convergence
#print axioms Farhi.Paper.law_limit
#print axioms Farhi.Paper.Binary.adjusted_id
#print axioms Farhi.Paper.Binary.decreasing_margin
#print axioms Farhi.Paper.Binary.derivative_e
#print axioms Farhi.Paper.Binary.bad_derivative
#print axioms Farhi.Paper.Binary.correction_step
#print axioms Farhi.Paper.edge_sum
#print axioms Farhi.Paper.edge_nn
#print axioms Farhi.Paper.mass_balance
#print axioms Farhi.Paper.direction
#print axioms Farhi.Paper.exit_cut
#print axioms Farhi.Paper.integrated
#print axioms Farhi.Paper.upper_reduction
#print axioms Farhi.Paper.P_one
#print axioms Farhi.Paper.at_two
#print axioms Farhi.Paper.extra_bounds
#print axioms Farhi.Paper.euler_two
#print axioms Farhi.Paper.Layers.constant_term
#print axioms Farhi.Paper.Layers.weighted_term
#print axioms Farhi.Paper.Layers.errors
#print axioms Farhi.Paper.Layers.plain_error
#print axioms Farhi.Paper.Layers.weight_error
#print axioms Farhi.Paper.Layers.transfer
#print axioms Farhi.Paper.Layers.layers_of_transfer
#print axioms Farhi.Paper.Binary.E_bounds
#print axioms Farhi.Paper.Binary.E_top
#print axioms Farhi.Paper.Binary.log_int
#print axioms Farhi.Paper.Binary.tail_moment
#print axioms Farhi.Paper.Binary.increasing
#print axioms Farhi.Paper.Binary.E_lower
#print axioms Farhi.Paper.Binary.e_integrable
#print axioms Farhi.Paper.Binary.E_deriv
#print axioms Farhi.Paper.Binary.E_change
#print axioms Farhi.Paper.Binary.F_identity
#print axioms Farhi.Paper.Binary.F_zero
#print axioms Farhi.Paper.Binary.F_deriv
#print axioms Farhi.Paper.Binary.F_equation
#print axioms Farhi.Paper.flux_fin
#print axioms Farhi.Paper.product_exit
#print axioms Farhi.Paper.Layers.Hstep
#print axioms Farhi.Paper.Layers.H2step
#print axioms Farhi.Paper.Layers.h2_bounds
#print axioms Farhi.Paper.Layers.cstep
#print axioms Farhi.Paper.Layers.c1
#print axioms Farhi.Paper.Layers.c2
#print axioms Farhi.Paper.Layers.c3
#print axioms Farhi.Paper.Layers.dc
#print axioms Farhi.Paper.Layers.c0
#print axioms Farhi.Paper.Layers.dc1
#print axioms Farhi.Paper.Layers.dc2
#print axioms Farhi.Paper.Layers.ddc1
#print axioms Farhi.Paper.Layers.hc
#print axioms Farhi.Paper.ae_cut
#print axioms Farhi.Paper.integrate_cut
#print axioms Farhi.Paper.flux_of_product
#print axioms Farhi.Paper.Layers.de
#print axioms Farhi.Paper.Layers.dcoef
#print axioms Farhi.Paper.Layers.log_over_square
#print axioms Farhi.Paper.Layers.square_log_over_linear
#print axioms Farhi.Paper.Odd.r_lt
#print axioms Farhi.Paper.Odd.cell_factor
#print axioms Farhi.Paper.Odd.cp_pos
#print axioms Farhi.Paper.Odd.excess
#print axioms Farhi.Paper.Odd.zero_bounds
#print axioms Farhi.Paper.norm_W
#print axioms Farhi.Paper.norm_lt
#print axioms Farhi.Paper.transfer_violations
#print axioms Farhi.Paper.supercritical
#print axioms Farhi.Paper.boundary_failure
#print axioms Farhi.Paper.rules_out
#print axioms Farhi.Paper.total_le
#print axioms Farhi.Paper.total_ac
#print axioms Farhi.Paper.gamma_moment
#print axioms Farhi.Paper.moment_zero
#print axioms Farhi.Paper.moment_one
#print axioms Farhi.Paper.Binary.B_zero
#print axioms Farhi.Paper.Binary.G_nonneg
#print axioms Farhi.Paper.Binary.correction_le
#print axioms Farhi.Paper.Binary.correction_mono
#print axioms Farhi.Paper.Binary.fixed_deriv
#print axioms Farhi.Paper.Binary.fixed_sign
#print axioms Farhi.Paper.Binary.largeH
#print axioms Farhi.Paper.Binary.B_anti
#print axioms Farhi.Paper.Odd.δpos
#print axioms Farhi.Paper.Odd.apos
#print axioms Farhi.Paper.Odd.cap_min
#print axioms Farhi.Paper.Odd.vanishes
#print axioms Farhi.Paper.Odd.step
#print axioms Farhi.Paper.Odd.step_loss
#print axioms Farhi.Paper.Odd.Hbound
#print axioms Farhi.Paper.Odd.d_bound
#print axioms Farhi.Paper.Odd.out_nn
#print axioms Farhi.Paper.Odd.tail_cell
#print axioms Farhi.Paper.Odd.a_deriv
#print axioms Farhi.Paper.Odd.tail_deriv
#print axioms Farhi.Paper.Odd.tail_ac
#print axioms Farhi.Paper.Odd.tail_ae
#print axioms Farhi.Paper.Odd.tail_anti
#print axioms Farhi.Paper.Odd.tail_zero
#print axioms Farhi.Paper.Odd.tail_nn
#print axioms Farhi.Paper.Odd.tail_limit
#print axioms Farhi.Paper.Chain.advance
#print axioms Farhi.Paper.Chain.next_step
#print axioms Farhi.Paper.Chain.saturated
#print axioms Farhi.Paper.Odd.av_bounds
#print axioms Farhi.Paper.Odd.av_summable
#print axioms Farhi.Paper.Odd.gain
#print axioms Farhi.Paper.cell_measurable
#print axioms Farhi.Paper.real_exit
#print axioms Farhi.Paper.lemma9
#print axioms Farhi.Paper.positive_product
#print axioms Farhi.Paper.actual_exit
#print axioms Farhi.Paper.Odd.first
#print axioms Farhi.Paper.Odd.second
#print axioms Farhi.Paper.Odd.inactive
#print axioms Farhi.Paper.Odd.rec_pos
#print axioms Farhi.Paper.Odd.rec_all
#print axioms Farhi.Paper.Chain.row
#print axioms Farhi.Paper.Chain.nn
#print axioms Farhi.Paper.Chain.supports
#print axioms Farhi.Paper.Chain.bounded
#print axioms Farhi.Paper.Chain.supplies
#print axioms Farhi.Paper.realize
#print axioms Farhi.Paper.integral_bound
#print axioms Farhi.Paper.upper_of_local
#print axioms Farhi.Paper.Binary.GH
#print axioms Farhi.Paper.Binary.log_step
#print axioms Farhi.Paper.Binary.base_cancel
#print axioms Farhi.Paper.Binary.gderiv
#print axioms Farhi.Paper.Binary.gstep
#print axioms Farhi.Paper.Binary.adjusted_deriv
#print axioms Farhi.Paper.Binary.cancellation
#print axioms Farhi.Paper.Chain.first
#print axioms Farhi.Paper.Chain.visit
#print axioms Farhi.Paper.Chain.cost_pos
#print axioms Farhi.Paper.Chain.ordered
#print axioms Farhi.Paper.Chain.proposition_chain
#print axioms Farhi.Paper.weight_id
#print axioms Farhi.Paper.L_top
#print axioms Farhi.Paper.Y_top
#print axioms Farhi.Paper.coeff_bounds
#print axioms Farhi.Paper.W_bounds
#print axioms Farhi.Paper.W_summable
#print axioms Farhi.Paper.sharp_of_strict
#print axioms Farhi.Paper.layers_above
#print axioms Farhi.V_le_inv
#print axioms Farhi.inv_le_U
#print axioms Farhi.Transform.even
#print axioms Farhi.Transform.odd
#print axioms Farhi.Transform.possible
#print axioms Farhi.Transform.forced
