import Triangular
import LateBridge
import LateCount
import LateFinal
import LateOpen
import LateRanks
import LateRegion
import LateSeed
import LateSignal
import LateTies
import Charges
import Halving
import LocalWait
import Narrow
import ReuseChain
import SharpBand
import ThirdOrder
import GridReuse

#print axioms Xinghan.Triangular.midpoint
#print axioms Xinghan.Triangular.weighted_pair
#print axioms Xinghan.Triangular.weighted_sum
#print axioms Xinghan.Triangular.signed_bound
#print axioms Xinghan.Triangular.pivot
#print axioms Xinghan.Triangular.round_bound
#print axioms Xinghan.Triangular.empty_charge
#print axioms Xinghan.Triangular.keep_gap
#print axioms Xinghan.Late.forever_iff
#print axioms Xinghan.Late.travel
#print axioms Xinghan.Late.complete_incident
#print axioms Xinghan.Late.reached_iff
#print axioms Xinghan.Late.exact_bridge
#print axioms Xinghan.Late.late_failure
#print axioms Xinghan.Late.count_fights
#print axioms Xinghan.Late.many_fights
#print axioms Xinghan.Late.quiet
#print axioms Xinghan.Late.tied_peak
#print axioms Xinghan.Late.aggregate
#print axioms Xinghan.Late.waiting_iff
#print axioms Xinghan.Late.one_parent
#print axioms Xinghan.Late.low_parent
#print axioms Xinghan.Late.forever_low
#print axioms Xinghan.Late.frozen
#print axioms Xinghan.Late.arithmetic_example
#print axioms Xinghan.Late.alone_before
#print axioms Xinghan.Late.start_bound
#print axioms Xinghan.Late.first_open
#print axioms Xinghan.Late.OpenAt.unique
#print axioms Xinghan.Late.lower_witness
#print axioms Xinghan.Late.OpenAt.witness
#print axioms Xinghan.Late.opening
#print axioms Xinghan.Late.OpenAt.clash
#print axioms Xinghan.Late.immediate
#print axioms Xinghan.Late.direct_iff
#print axioms Xinghan.Late.local_total
#print axioms Xinghan.Late.rooted
#print axioms Xinghan.Late.ranked
#print axioms Xinghan.Late.Prior_descent
#print axioms Xinghan.Late.rank_iff
#print axioms Xinghan.Late.event_of_lower
#print axioms Xinghan.Late.conflict_of_death
#print axioms Xinghan.Late.no_tie
#print axioms Xinghan.Late.prefix_exact
#print axioms Xinghan.Late.SeedCut.mono
#print axioms Xinghan.Late.seed_cut
#print axioms Xinghan.Late.SeedAt.older
#print axioms Xinghan.Late.waiting
#print axioms Xinghan.Late.whole
#print axioms Xinghan.Late.retained
#print axioms Xinghan.Late.wait_count
#print axioms Xinghan.Late.uniform
#print axioms Xinghan.Late.parent_union
#print axioms Xinghan.Late.Closed.self
#print axioms Xinghan.Late.Closed.child
#print axioms Xinghan.Late.seed_route
#print axioms Xinghan.Late.open_route
#print axioms Xinghan.Late.count_gap
#print axioms Xinghan.Late.finite_seeds
#print axioms Xinghan.Late.Arrived.mono
#print axioms Xinghan.Late.Arrived.along
#print axioms Xinghan.Late.old_bound
#print axioms Xinghan.Late.no_signal
#print axioms Xinghan.Late.first_signal
#print axioms Xinghan.Late.release_iff
#print axioms Xinghan.Late.separate
#print axioms Xinghan.Late.Release.clash
#print axioms Xinghan.Late.Release.unique
#print axioms Xinghan.Late.reached_signal
#print axioms Xinghan.Late.direct_tie
#print axioms Xinghan.Late.no_reflection
#print axioms Xinghan.Late.three_progression
#print axioms Xinghan.Late.mod_six
#print axioms Xinghan.Late.direct_link
#print axioms Xinghan.Late.tie_gap
#print axioms Xinghan.Charges.cost_criterion
#print axioms Xinghan.Charges.integer_budget
#print axioms Xinghan.Charges.edge_loss
#print axioms Xinghan.Charges.balancing
#print axioms Xinghan.Charges.monotone
#print axioms Xinghan.Halving.equal_mass
#print axioms Xinghan.Halving.dyadic_loss
#print axioms Xinghan.Halving.payment
#print axioms Xinghan.Late.gap_seed
#print axioms Xinghan.Late.all_tests
#print axioms Xinghan.Late.local_transfer
#print axioms Xinghan.Late.parents_test
#print axioms Xinghan.Narrow.compatible
#print axioms Xinghan.Narrow.pair_bound
#print axioms Xinghan.Narrow.read3_formula
#print axioms Xinghan.Narrow.triangle_clip
#print axioms Xinghan.Narrow.triple_bound
#print axioms Xinghan.Narrow.rows_needed
#print axioms Xinghan.ReuseChain.difference
#print axioms Xinghan.ReuseChain.eliminate
#print axioms Xinghan.ReuseChain.endcap
#print axioms Xinghan.ReuseChain.one_step
#print axioms Xinghan.ReuseChain.cancellation
#print axioms Xinghan.ReuseChain.transition
#print axioms Xinghan.SharpBand.one_low
#print axioms Xinghan.SharpBand.crossed
#print axioms Xinghan.SharpBand.two_low_piece
#print axioms Xinghan.SharpBand.two_low
#print axioms Xinghan.SharpBand.no_low
#print axioms Xinghan.SharpBand.sharp_count
#print axioms Xinghan.ThirdOrder.signal
#print axioms Xinghan.ThirdOrder.positive
#print axioms Xinghan.ThirdOrder.invisible
#print axioms Xinghan.ThirdOrder.exact_data
#print axioms Xinghan.ThirdOrder.reversal
#print axioms Xinghan.ThirdOrder.sign_switch
#print axioms Xinghan.ThirdOrder.three_factor_iff
#print axioms Xinghan.GridReuse.one_row
#print axioms Xinghan.GridReuse.grid_bound
#print axioms Xinghan.GridReuse.rational_spacing
#print axioms Xinghan.GridReuse.quadratic_bound
