import Score
import ForceBands
import ForceCone
import ForceExample
import ForcePack
import ForceProfile
import ForceTrack
import BranchCost
import FibreKernel
import PriceRank
import PriceRepair
import QuarterSplit
import RecoveryBound
import StepCost
import ColorGram

#print axioms Xinghan.Score.debit_bounds
#print axioms Xinghan.Score.covered
#print axioms Xinghan.Score.three_signs
#print axioms Xinghan.Score.score_min
#print axioms Xinghan.Score.lift_score
#print axioms Xinghan.Score.force_rows
#print axioms Xinghan.Score.weighted_schur
#print axioms Xinghan.Score.delete_cost
#print axioms Xinghan.Score.cover_cost
#print axioms Xinghan.Score.vertex_cost
#print axioms Xinghan.Score.edge_cost
#print axioms Xinghan.Force.damage
#print axioms Xinghan.Force.survive
#print axioms Xinghan.Force.unhit
#print axioms Xinghan.Force.upper_clean
#print axioms Xinghan.Force.lower_clean
#print axioms Xinghan.Force.Good.small
#print axioms Xinghan.Force.wire
#print axioms Xinghan.Force.Spread.included
#print axioms Xinghan.Force.Spread.low_difference
#print axioms Xinghan.Force.Spread.low_sum
#print axioms Xinghan.Force.Spread.rectangle
#print axioms Xinghan.Force.Spread.crowded
#print axioms Xinghan.Force.Spread.window
#print axioms Xinghan.Force.Spread.reaches_fixed
#print axioms Xinghan.Force.Spread.first_record
#print axioms Xinghan.Force.example_twenty
#print axioms Xinghan.Force.mod_five
#print axioms Xinghan.Force.pack
#print axioms Xinghan.Force.forced
#print axioms Xinghan.Force.sibling_paths
#print axioms Xinghan.Force.sibling_join
#print axioms Xinghan.Force.Spread.recorded_iff
#print axioms Xinghan.Force.Spread.blocked
#print axioms Xinghan.Force.Spread.opened
#print axioms Xinghan.Force.Spread.profile
#print axioms Xinghan.Force.Spread.root_join
#print axioms Xinghan.Force.Spread.multiscale
#print axioms Xinghan.Force.as_ray
#print axioms Xinghan.Force.keep
#print axioms Xinghan.Force.cross
#print axioms Xinghan.Force.ordinary
#print axioms Xinghan.Force.skip
#print axioms Xinghan.Force.align
#print axioms Xinghan.Force.sibling
#print axioms Xinghan.Force.Track.path
#print axioms Xinghan.Force.Track.parity
#print axioms Xinghan.Force.label_size
#print axioms Xinghan.Force.middle_size
#print axioms Xinghan.Force.Track.size
#print axioms Xinghan.Force.Track.snoc
#print axioms Xinghan.BranchCost.contains
#print axioms Xinghan.BranchCost.point_bound
#print axioms Xinghan.BranchCost.refine_cover
#print axioms Xinghan.BranchCost.through
#print axioms Xinghan.BranchCost.one_le
#print axioms Xinghan.BranchCost.zero_iff
#print axioms Xinghan.BranchCost.triangle
#print axioms Xinghan.FibreKernel.factor
#print axioms Xinghan.FibreKernel.total_mass
#print axioms Xinghan.FibreKernel.indicator
#print axioms Xinghan.FibreKernel.orthogonal
#print axioms Xinghan.FibreKernel.K_read
#print axioms Xinghan.FibreKernel.K_square
#print axioms Xinghan.FibreKernel.mixed
#print axioms Xinghan.FibreKernel.reads_hit
#print axioms Xinghan.FibreKernel.reproduces
#print axioms Xinghan.PriceRank.active_rank
#print axioms Xinghan.PriceRank.rank_bound
#print axioms Xinghan.PriceRank.approximate
#print axioms Xinghan.PriceRank.span_cost
#print axioms Xinghan.PriceRepair.safe_sub
#print axioms Xinghan.PriceRepair.difference
#print axioms Xinghan.PriceRepair.coefficient_bound
#print axioms Xinghan.PriceRepair.reads
#print axioms Xinghan.PriceRepair.unsafe_cost
#print axioms Xinghan.QuarterSplit.margin
#print axioms Xinghan.QuarterSplit.box
#print axioms Xinghan.QuarterSplit.keep
#print axioms Xinghan.QuarterSplit.expand
#print axioms Xinghan.QuarterSplit.assemble
#print axioms Xinghan.QuarterSplit.abs_schur
#print axioms Xinghan.QuarterSplit.gap
#print axioms Xinghan.RecoveryBound.weighted
#print axioms Xinghan.RecoveryBound.tail
#print axioms Xinghan.RecoveryBound.repair
#print axioms Xinghan.RecoveryBound.restricted
#print axioms Xinghan.RecoveryBound.midpoint
#print axioms Xinghan.RecoveryBound.clip_midpoint
#print axioms Xinghan.StepCost.event_ratio
#print axioms Xinghan.StepCost.bit
#print axioms Xinghan.StepCost.drop_bit
#print axioms Xinghan.StepCost.crossing
#print axioms Xinghan.StepCost.erased_force
#print axioms Xinghan.ColorGram.other_colors
#print axioms Xinghan.ColorGram.mixed_paths
#print axioms Xinghan.ColorGram.incident_mass
#print axioms Xinghan.ColorGram.sum_square_roots
