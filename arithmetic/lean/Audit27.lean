import FaceCost
import FaceLift
import BlockMiss
import LabelBridge
import PairWire
import RichBridge
import RichTable
import AxisSwap
import Contrast
import FaceDifference
import FaceTransfer
import Concurrent
import Interaction

#print axioms Xinghan.FaceCost.flat
#print axioms Xinghan.FaceCost.tilt
#print axioms Xinghan.FaceCost.limit72
#print axioms Xinghan.FaceCost.critical
#print axioms Xinghan.FaceCost.witness
#print axioms Xinghan.FaceLift.collapse
#print axioms Xinghan.FaceLift.mass
#print axioms Xinghan.FaceLift.evaluate
#print axioms Xinghan.FaceLift.moment_cancel
#print axioms Xinghan.FaceLift.sq
#print axioms Xinghan.FaceLift.combined
#print axioms Xinghan.FaceLift.bound
#print axioms Xinghan.FaceLift.triangle_frame
#print axioms Xinghan.FaceLift.spectral_loss
#print axioms Xinghan.FaceLift.pair_error
#print axioms Xinghan.FaceLift.diagonaldom
#print axioms Xinghan.FaceLift.three_levels
#print axioms Xinghan.FaceLift.minrows
#print axioms Xinghan.StarBirth.menu_count
#print axioms Xinghan.StarBirth.multi_blocks
#print axioms Xinghan.StarBirth.miss_cover
#print axioms Xinghan.StarBirth.true_cluster
#print axioms Xinghan.StarBirth.armed_hit
#print axioms Xinghan.StarBirth.armed_small
#print axioms Xinghan.StarBirth.armed_equiv
#print axioms Xinghan.StarBirth.menus_complete
#print axioms Xinghan.StarBirth.bridge_residual
#print axioms Xinghan.StarBirth.live_of_ray
#print axioms Xinghan.StarBirth.blocked
#print axioms Xinghan.StarBirth.gap_family_force
#print axioms Xinghan.StarBirth.collision
#print axioms Xinghan.StarBirth.self_pick
#print axioms Xinghan.StarBirth.single_bill
#print axioms Xinghan.StarBirth.wire_budget
#print axioms Xinghan.StarBirth.safe_table
#print axioms Xinghan.StarBirth.shield
#print axioms Xinghan.StarBirth.rate_floor
#print axioms Xinghan.StarBirth.insert_copies
#print axioms Xinghan.StarBirth.keep
#print axioms Xinghan.StarBirth.buy
#print axioms Xinghan.StarBirth.many
#print axioms Xinghan.StarBirth.rich
#print axioms Xinghan.AxisSwap.zero_when_cd
#print axioms Xinghan.AxisSwap.mixed_price
#print axioms Xinghan.AxisSwap.miss_cross
#print axioms Xinghan.AxisSwap.new_face
#print axioms Xinghan.Contrast.mean_barrier
#print axioms Xinghan.Contrast.enough
#print axioms Xinghan.Contrast.vanish
#print axioms Xinghan.FaceDifference.split
#print axioms Xinghan.FaceDifference.inverse
#print axioms Xinghan.FaceDifference.pivot
#print axioms Xinghan.FaceDifference.cascade
#print axioms Xinghan.FaceDifference.force
#print axioms Xinghan.FaceDifference.budget_step
#print axioms Xinghan.FaceDifference.maynard_box
#print axioms Xinghan.FaceTransfer.moved_pair
#print axioms Xinghan.FaceTransfer.step
#print axioms Xinghan.FaceTransfer.descent
#print axioms Xinghan.FaceTransfer.total
#print axioms Xinghan.Concurrent.weaken
#print axioms Xinghan.Concurrent.times
#print axioms Xinghan.Concurrent.collision
#print axioms Xinghan.Concurrent.average_square
#print axioms Xinghan.Concurrent.extension
#print axioms Xinghan.Concurrent.signed_transfer
#print axioms Xinghan.Concurrent.branch
#print axioms Xinghan.Concurrent.opposite_cost
#print axioms Xinghan.Interaction.collapse
#print axioms Xinghan.Interaction.recovery
#print axioms Xinghan.Interaction.table
#print axioms Xinghan.Interaction.hits
#print axioms Xinghan.Interaction.exact_decoder
