import DirectProof
import PrimeCrossing

/- Definitions, manuscript results and their axiom reports. -/
#print Farhi.Primitive
#print Farhi.w
#print Farhi.F
#print Farhi.primes
#print Farhi.piSum
#print Farhi.threshold
#print Farhi.values
#print Farhi.BeatsPrimes
#print Farhi.Sharp
#print Farhi.layer
#print Farhi.Above
#print Farhi.TailSharp
#print Farhi.Paper.b
#print Farhi.Paper.κ
#print Farhi.Paper.γ
#print Farhi.Paper.term
#print Farhi.Paper.So
#print Farhi.Paper.Cstar
#print Farhi.Paper.betaStar
#print Farhi.Paper.Xi2
#print Farhi.Paper.factor
#print Farhi.Paper.P
#print Farhi.Paper.P2
#print Farhi.Paper.L
#print Farhi.Paper.Y
#print Farhi.Paper.value
#print Farhi.Paper.converges
#print Farhi.Paper.W
#print Farhi.Paper.coeff
#print Farhi.Paper.strictTail
#print Farhi.Paper.sharpTail
#print Farhi.Paper.Theorem2
#print Farhi.Paper.WeightedCorollary3
#print Farhi.Paper.Theorem14
#print Farhi.Paper.Theorem15

#print Farhi.Jumps.Good
#print Farhi.Jumps.frac
#check Farhi.Jumps.independent
#check Farhi.Jumps.expected_count
#check Farhi.Jumps.good_ae
#check Farhi.Jumps.ordered_jumps
#check Farhi.Jumps.total_jump_mass
#check Farhi.Jumps.process
#check Farhi.Jumps.product_law
#check Farhi.Jumps.jump_density
#check Farhi.Jumps.entrance
#check Farhi.Jumps.proposition4
#check Farhi.Jumps.Argument.theorem1_via_layer_limit
#check Farhi.Jumps.Jensen.average
#check Farhi.Jumps.Jensen.composite_all
#check Farhi.Paper.ViaLayers.plain_limit
#check Farhi.Paper.ViaLayers.shifted_limit
#check Farhi.Paper.ViaLayers.theorem1
#check Farhi.Paper.ViaLayers.eventually_beats
#check Farhi.Paper.ViaLayers.corollary3
#check Farhi.exact_tail
#check Farhi.V_le_inv
#check Farhi.inv_le_U
#check Farhi.Transform.even
#check Farhi.Transform.odd
#check Farhi.Transform.possible
#check Farhi.Transform.forced
#print Farhi.Jumps.Stable.J
#print Farhi.stability
#print Farhi.stabilityValues
#print Farhi.distanceSum
#print Farhi.Pointwise
#check Farhi.Jumps.Tail.partial_summation
#check Farhi.Jumps.Stable.rough
#check Farhi.Jumps.Stable.from_two
#check Farhi.Jumps.Stable.cases_J
#check Farhi.Jumps.Stable.theorem7
#check Farhi.Jumps.Stable.corollary8
#check Farhi.Jumps.Stable.subsequence
#check Farhi.Jumps.Stable.avoid_early
#print Farhi.Paper.Laws
#check Farhi.Paper.full_lemma9
#check Farhi.Paper.actual_exit
#check Farhi.Paper.Odd.rec_all
#print Farhi.Paper.Binary.rho
#print Farhi.Paper.Binary.allowance
#check Farhi.Paper.Binary.lemma10
#check Farhi.Paper.Binary.modified
#check Farhi.Paper.OddProof.lemma12
#print Farhi.Paper.Endpoint.factor
#check Farhi.Paper.Endpoint.factorization
#print Farhi.Paper.Laplace.ExitBound
#check Farhi.Paper.Laplace.scalar_estimate
#check Farhi.Paper.OddProof.exit_zero
#check Farhi.Paper.OddProof.exit_modified
#check Farhi.Paper.OddProof.theorem2_upper
#check Farhi.Paper.OddProof.corollary3_weighted
#check Farhi.Paper.OddProof.theorem15_upper

#check Farhi.Paper.RegularEuler.expansion
#check Farhi.Paper.RegularEuler.xi_two
#check Farhi.Paper.Continued.kernel_error
#print Farhi.Paper.Continued.Continuation
#print Farhi.Paper.Continued.Formula
#print Farhi.Paper.Continued.D
#print Farhi.Paper.Continued.kernel
#print Farhi.Paper.Continued.correction
#print Farhi.Paper.RegularEuler.reg
#print Farhi.Paper.PoleProof.Replacement
#print Farhi.Paper.Transfer.Deformation
#print Farhi.Paper.Transfer.Sector
#print Farhi.Paper.AtEquality.Base
#print Farhi.Paper.AtEquality.Added
#check Farhi.Paper.Disk.analytic
#check Farhi.Paper.Disk.disk_series
#check Farhi.Paper.Disk.lemma13
#check Farhi.Paper.Continued.full_lemma13
#check Farhi.Paper.Disk.theorem2
#check Farhi.Paper.Finer.J_expansion
#check Farhi.Paper.Finer.base
#check Farhi.Paper.Finer.added
#check Farhi.Paper.Cauchy.cauchy_estimate
#check Farhi.Paper.Cauchy.coefficients
#check Farhi.Paper.Principal.ordinary_scaled
#check Farhi.Paper.Principal.weighted_scaled
#check Farhi.Paper.Wide.auxiliary_bound
#check Farhi.Paper.Slope.Taylor
#print Farhi.Paper.Principal.Continued
#print Farhi.Paper.Wide.cutoff
#check Farhi.Paper.Model.both_series
#print Farhi.Paper.Final.slope
#print Farhi.Paper.Disk.co
#print Farhi.Paper.sequence
#print Farhi.Paper.test
#check Farhi.Paper.Final.normalized
#check Farhi.Paper.Final.ordinary
#check Farhi.Paper.Final.weighted
#check Farhi.Paper.Final.theorem14
#check Farhi.Paper.ViaLayers.endpoint_deficit
#check Farhi.Paper.ViaLayers.all_high
#check Farhi.Paper.ViaLayers.plain_below
#check Farhi.Paper.ViaLayers.witnesses
#check Farhi.Paper.Final.thresholds_and_layers
#check Farhi.Paper.Direct.zero_sum
#check Farhi.Paper.Direct.theorem2
#check Farhi.Paper.Direct.weighted_corollary
#check Farhi.Paper.Direct.theorem15
#check Farhi.Paper.Direct.manuscript
#print Farhi.AppendixB.reciprocalEstimate
#check Farhi.AppendixB.after_cut
#check Farhi.AppendixB.finite_sum
#check Farhi.AppendixB.main_bounds
#check Farhi.AppendixB.from_citation
#check Farhi.crossing_enclosed
#check Farhi.threshold_unique
#check Farhi.Paper.Finer.theorem15

#print axioms Farhi.Jumps.proposition4
#print axioms Farhi.Paper.ViaLayers.theorem1
#print axioms Farhi.Paper.Direct.manuscript
#print axioms Farhi.Paper.Direct.theorem2
#print axioms Farhi.Paper.Direct.theorem15
#print axioms Farhi.Paper.ViaLayers.corollary3
#print axioms Farhi.Jumps.Stable.theorem7
#print axioms Farhi.Jumps.Stable.corollary8
#print axioms Farhi.crossing_enclosed
#print axioms Farhi.AppendixB.from_citation
#print axioms Farhi.Jumps.Argument.theorem1_via_layer_limit
#print axioms Farhi.Paper.OddProof.lemma12
#print axioms Farhi.Paper.OddProof.theorem2_upper
#print axioms Farhi.Paper.OddProof.corollary3_weighted
#print axioms Farhi.Paper.OddProof.theorem15_upper
#print axioms Farhi.Paper.Disk.theorem2
#print axioms Farhi.Paper.Final.theorem14
#print axioms Farhi.Paper.Final.thresholds_and_layers
#print axioms Farhi.Paper.Finer.theorem15
