import DirectProof
import PrimeCrossing
import Lean.Util.CollectAxioms

/- Inspect the constants visited by Lean's own axiom collector. These checks
   also traverse constants used to define types. They add no proof premises. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let routes : List (Name × List Name) := [
    (`Farhi.Jumps.proposition4,
      [`Farhi.Jumps.good_ae, `Farhi.Jumps.jump_density, `Farhi.Jumps.entrance,
       `Farhi.Jumps.Jensen.average, `Farhi.Jumps.first_law, `Farhi.Jumps.positive_pairs]),
    (`Farhi.Paper.ViaLayers.theorem1,
      [`Farhi.Jumps.proposition4, `Farhi.Jumps.Argument.cut,
       `Farhi.Paper.ViaLayers.shifted_limit, `Farhi.Paper.ViaLayers.two_pow,
       `Farhi.Paper.Final.theorem14]),
    (`Farhi.Jumps.Stable.theorem7,
      [`Farhi.Jumps.Stable.cases_J, `Farhi.Jumps.Stable.rough,
       `Farhi.Jumps.Tail.partial_summation, `Farhi.Jumps.Stable.layer_sharp]),
    (`Farhi.Jumps.Stable.corollary8,
      [`Farhi.Jumps.Stable.theorem7, `Farhi.Jumps.Stable.agreement,
       `Farhi.Jumps.Stable.nonprime, `Farhi.Paper.ViaLayers.shifted_limit]),
    (`Farhi.Paper.Direct.theorem2,
      [`Farhi.Paper.OddProof.exit_zero, `Farhi.Paper.Disk.disk_series,
       `Farhi.Paper.Continued.replacement, `Farhi.Paper.Direct.supercritical_layers]),
    (`Farhi.Paper.Final.theorem14,
      [`Farhi.Paper.Model.both_series, `Farhi.Paper.Final.ordinary, `Farhi.Paper.Final.weighted,
       `Farhi.Paper.Principal.ordinary_scaled, `Farhi.Paper.Principal.weighted_scaled,
       `Farhi.Paper.Cauchy.coefficients, `Farhi.Paper.Cauchy.cauchy_estimate]),
    (`Farhi.Paper.Direct.theorem15,
      [`Farhi.Paper.OddProof.exit_modified, `Farhi.Paper.Finer.base,
       `Farhi.Paper.Finer.added, `Farhi.Paper.Finer.J_expansion,
       `Farhi.Paper.last_cancellation, `Farhi.Paper.Direct.next_failure]),
    (`Farhi.Paper.Direct.manuscript,
      [`Farhi.Paper.ViaLayers.theorem1, `Farhi.Paper.Direct.theorem2,
       `Farhi.Paper.Direct.weighted_corollary, `Farhi.Paper.Final.theorem14, `Farhi.Paper.Direct.theorem15,
       `Farhi.Paper.Direct.zero_sum, `Farhi.Paper.Direct.weighted_sum]),
    (`Farhi.AppendixB.from_citation,
      [`Farhi.AppendixB.partial_summation, `Farhi.AppendixB.finite_sum,
       `Farhi.AppendixB.main_bounds, `Farhi.AppendixB.numeric_tail])]
  for (root, checks) in routes do
    let (_, deps) := ((CollectAxioms.collect root).run env).run {}
    let missing := checks.filter fun n => !deps.visited.contains n
    if !missing.isEmpty then throwError "{root} missing {missing}"
    if deps.visited.toList.any (fun n => (`Farhi.Paper.Chain).isPrefixOf n) then
      throwError "{root} depends on the earlier interval chain"
    logInfo m!"PASS {root} uses {checks}. No dependency in Farhi.Paper.Chain."
    if root == `Farhi.Paper.Direct.manuscript then
      for n in [`Farhi.sharp_erdos_sums, `Farhi.Root.sharp, `Farhi.lower_one, `Farhi.high_challenger] do
        if deps.visited.contains n then throwError "Earlier proof still used: {n}"
        logInfo m!"PASS combined result excludes {n}"
    for n in [`Farhi.lower_one, `Farhi.sharp_erdos_sums, `Farhi.crossing_enclosed] do
      if deps.visited.contains n then logInfo m!"  Also uses {n}"

#print axioms Farhi.Paper.Direct.manuscript
