import Basin
import Core
import Surgery
import BoundaryRows
import ContextGate
import Dynamic
import Exceptional
import ExitCut
import FrequencyPath
import Grid978
import Grid980
import Grid985
import Reflection
import SevenFrame
import SevenBudget
import StarBudget
import StarFour
import ThinStrip

#print axioms Xinghan.Surgery.count_all
#print axioms Xinghan.Surgery.enough_of_few
#print axioms Xinghan.Surgery.propagate
#print axioms Xinghan.Surgery.close_basin
#print axioms Xinghan.Surgery.mono_typ
#print axioms Xinghan.Surgery.append_drop
#print axioms Xinghan.Surgery.transfer_drop
#print axioms Xinghan.Surgery.bad_up
#print axioms Xinghan.Surgery.good_typical
#print axioms Xinghan.Surgery.dichotomy
#print axioms Xinghan.Surgery.Plan.anchor_live
#print axioms Xinghan.Surgery.odd_live
#print axioms Xinghan.Surgery.edited
#print axioms Xinghan.Surgery.common_source
#print axioms Xinghan.Surgery.live_path
#print axioms Xinghan.Surgery.same_component
#print axioms Xinghan.Surgery.le_drop
#print axioms Xinghan.Surgery.Plan.prefix_ok
#print axioms Xinghan.Surgery.Plan.above
#print axioms Xinghan.Surgery.Plan.no_edge
#print axioms Xinghan.Surgery.Plan.below
#print axioms Xinghan.Surgery.Plan.ordinary
#print axioms Xinghan.Surgery.Plan.apex
#print axioms Xinghan.Surgery.Plan.to_anchor
#print axioms Xinghan.Surgery.Plan.connected
#print axioms Xinghan.Surgery.Plan.conflict
#print axioms Xinghan.Surgery.Plan.thin_miss
#print axioms Xinghan.Surgery.Plan.small_half
#print axioms Xinghan.Surgery.Plan.thin_patch
#print axioms Xinghan.BoundaryRows.budget
#print axioms Xinghan.BoundaryRows.small
#print axioms Xinghan.BoundaryRows.large
#print axioms Xinghan.BoundaryRows.window
#print axioms Xinghan.ContextGate.restrict_test
#print axioms Xinghan.ContextGate.iff_front
#print axioms Xinghan.ContextGate.loses
#print axioms Xinghan.ContextGate.join
#print axioms Xinghan.ContextGate.continuation
#print axioms Xinghan.ContextGate.strict_example
#print axioms Xinghan.ContextGate.representation
#print axioms Xinghan.ContextGate.marginal_iff
#print axioms Xinghan.Dynamic.debit
#print axioms Xinghan.Dynamic.initial
#print axioms Xinghan.Dynamic.shrink
#print axioms Xinghan.Dynamic.endpoints
#print axioms Xinghan.Dynamic.lengths
#print axioms Xinghan.Dynamic.meeting_length
#print axioms Xinghan.Dynamic.triangle
#print axioms Xinghan.Dynamic.next_bound
#print axioms Xinghan.Dynamic.near_bound
#print axioms Xinghan.Dynamic.move_bound
#print axioms Xinghan.Dynamic.at_sixty
#print axioms Xinghan.Exceptional.marked_sq
#print axioms Xinghan.Exceptional.exceptional
#print axioms Xinghan.Exceptional.multiples
#print axioms Xinghan.Surgery.along
#print axioms Xinghan.Surgery.outside
#print axioms Xinghan.Surgery.cut_iff
#print axioms Xinghan.Surgery.descend_lt
#print axioms Xinghan.Surgery.merge_drop
#print axioms Xinghan.Surgery.first_step
#print axioms Xinghan.Surgery.exit_fork
#print axioms Xinghan.Surgery.exceptional_fork
#print axioms Xinghan.Surgery.live_fork
#print axioms Xinghan.FrequencyPath.bounded
#print axioms Xinghan.FrequencyPath.witness
#print axioms Xinghan.FrequencyPath.price
#print axioms Xinghan.FrequencyPath.window
#print axioms Xinghan.Grid978.total_eq
#print axioms Xinghan.Grid978.min_le
#print axioms Xinghan.Grid978.min_value
#print axioms Xinghan.Grid978.upper_value
#print axioms Xinghan.Grid978.lower_value
#print axioms Xinghan.Grid978.all_pos
#print axioms Xinghan.Grid978.gap
#print axioms Xinghan.Grid980.total_eq
#print axioms Xinghan.Grid980.min_le
#print axioms Xinghan.Grid980.min_value
#print axioms Xinghan.Grid980.upper_value
#print axioms Xinghan.Grid980.lower_value
#print axioms Xinghan.Grid980.all_pos
#print axioms Xinghan.Grid980.gap
#print axioms Xinghan.Grid985.total_eq
#print axioms Xinghan.Grid985.min_le
#print axioms Xinghan.Grid985.min_value
#print axioms Xinghan.Grid985.upper_value
#print axioms Xinghan.Grid985.lower_value
#print axioms Xinghan.Grid985.all_pos
#print axioms Xinghan.Grid985.gap
#print axioms Xinghan.Reflection.debit
#print axioms Xinghan.Reflection.initial
#print axioms Xinghan.Reflection.shrink
#print axioms Xinghan.Reflection.endpoints
#print axioms Xinghan.Reflection.lengths
#print axioms Xinghan.Reflection.triangle
#print axioms Xinghan.Reflection.next_bound
#print axioms Xinghan.Reflection.near_bound
#print axioms Xinghan.Reflection.move_bound
#print axioms Xinghan.Reflection.at_sixty
#print axioms Xinghan.Seven.total
#print axioms Xinghan.Seven.expense
#print axioms Xinghan.Seven.shift
#print axioms Xinghan.Seven.cancel
#print axioms Xinghan.Seven.per_unit
#print axioms Xinghan.Seven.cap
#print axioms Xinghan.Seven.refutation
#print axioms Xinghan.StarFour.separated
#print axioms Xinghan.StarFour.per_unit
#print axioms Xinghan.StarFour.cap
#print axioms Xinghan.StarFour.refutation
#print axioms Xinghan.StarFour.total
#print axioms Xinghan.StarFour.expense
#print axioms Xinghan.StarFour.power
#print axioms Xinghan.StarFour.size
#print axioms Xinghan.StarFour.cheap_pair
#print axioms Xinghan.StarFour.low
#print axioms Xinghan.StarFour.cancel
#print axioms Xinghan.StarFour.scalar
#print axioms Xinghan.StarFour.cauchy
#print axioms Xinghan.ThinStrip.chain
#print axioms Xinghan.ThinStrip.pair_barrier
#print axioms Xinghan.ThinStrip.turn
#print axioms Xinghan.ThinStrip.cross
#print axioms Xinghan.ThinStrip.drift
#print axioms Xinghan.ThinStrip.triple_barrier
#print axioms Xinghan.ThinStrip.triple_value
#print axioms Xinghan.ThinStrip.endpoint
