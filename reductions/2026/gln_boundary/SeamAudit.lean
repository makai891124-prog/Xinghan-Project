import SeamGraph
import SeamTransport
import SeamFeedback
import SeamClean
import SeamFaceTop

open Xinghan.Boundary

#check standard
#print axioms Xinghan.Boundary.standard
#print axioms size_formula
#print axioms StripNet.count
#print axioms Xinghan.Boundary.Palette.invert
#print axioms Xinghan.Boundary.Palette.all_zero
#print axioms Xinghan.Boundary.Palette.lift_zero
#print axioms Xinghan.Boundary.Palette.two_directions
#print axioms Xinghan.Boundary.Palette.prune
#print axioms Xinghan.Boundary.Palette.find
#print axioms Xinghan.Boundary.Palette.glue
#print axioms Xinghan.Boundary.Palette.fullTwist_low
#print axioms Xinghan.Boundary.Palette.fullTwist_top
#print axioms Xinghan.Boundary.Palette.classify_high
#print axioms Xinghan.Boundary.Palette.missing_profile
#print axioms Xinghan.Boundary.Palette.valid_size
#print axioms Xinghan.Boundary.Palette.tomography
#print axioms Xinghan.Boundary.Palette.minimum
#print axioms Xinghan.Boundary.Palette.omit_one
#print axioms Xinghan.Boundary.Palette.wire_middle
#print axioms Xinghan.Boundary.Palette.pass4_charge
#print axioms Xinghan.Boundary.Palette.universal_gate
#print axioms Xinghan.Boundary.Palette.program_on
#print axioms Xinghan.Boundary.Palette.flat_on
#print axioms Xinghan.Boundary.Palette.twisted_on
#print axioms Xinghan.Boundary.Palette.sharp_network
#print axioms Xinghan.Boundary.Palette.same_by_caps
#print axioms Xinghan.Boundary.Palette.separation_rank
#print axioms Xinghan.Boundary.Palette.separation_attained
#print axioms Xinghan.Boundary.Palette.two_cuts
#print axioms Xinghan.Boundary.Palette.side_balance
#print axioms Xinghan.Boundary.Palette.response_exact
#print axioms Xinghan.Boundary.Palette.seam_test
#print axioms Xinghan.Boundary.Palette.all_choices
#print axioms Xinghan.Boundary.Palette.polygon
#print axioms Xinghan.Boundary.Palette.face_bound
#print axioms Xinghan.Boundary.Palette.face_glue
#print axioms Xinghan.Boundary.Palette.pass1_charge
#print axioms Xinghan.Boundary.Palette.change_frame
#print axioms Xinghan.Boundary.Palette.trace_formula
#print axioms Xinghan.Boundary.Palette.face_spectrum
#print axioms Xinghan.Boundary.Palette.face_hit
#print axioms Xinghan.Boundary.Palette.face_optimal
#print axioms Xinghan.Boundary.Palette.bare_face_cap
#print axioms Xinghan.Boundary.Palette.integer_step
#print axioms Xinghan.Boundary.Palette.global_transform
#print axioms Xinghan.Boundary.Palette.contraction
#print axioms Xinghan.Boundary.Palette.parity_sum
#print axioms Xinghan.Boundary.Palette.global_budget
#print axioms Xinghan.Boundary.Palette.unmarked_region
#print axioms Xinghan.Boundary.Palette.conservation
#print axioms Xinghan.Boundary.Palette.cut_bound
#print axioms Xinghan.Boundary.Palette.all_cuts
#print axioms Xinghan.Boundary.Palette.rigid_parity
#print axioms Xinghan.Boundary.Palette.rigidity_iff
#print axioms Xinghan.Boundary.Palette.joint_witness
#print axioms Xinghan.Boundary.Palette.closed_criterion
#print axioms Xinghan.Boundary.Palette.clean_rep
#print axioms Xinghan.Boundary.Palette.clean_criterion
#print axioms Xinghan.Boundary.Side.enlarge
#print axioms Xinghan.Boundary.Palette.leg_commute
#print axioms Xinghan.Boundary.Palette.leg_cycle
#print axioms Xinghan.Boundary.Palette.leg_moment
#print axioms Xinghan.Boundary.Palette.projector_value
#print axioms Xinghan.Boundary.Palette.spectral
#print axioms Xinghan.Boundary.Palette.leg_eigen
#print axioms Xinghan.Boundary.Palette.orbit_space
#print axioms Xinghan.Boundary.Palette.orbit_rank
#print axioms Xinghan.Boundary.Palette.joint_rank
#print axioms Xinghan.Boundary.Palette.joint_budget
#print axioms Xinghan.Boundary.Palette.rank_forces_reading
#print axioms Xinghan.Boundary.Palette.double_moment
#print axioms Xinghan.Boundary.Palette.fibre_test
#print axioms Xinghan.Boundary.Palette.fibre_plain
#print axioms Xinghan.Boundary.Palette.one_cost
#print axioms Xinghan.Boundary.Palette.two_cost
#print axioms Xinghan.Boundary.Palette.sparse
#print axioms Xinghan.Boundary.Palette.feedback
#print axioms Xinghan.Boundary.Palette.seam_free
#print axioms Xinghan.Boundary.Palette.response_shift
#print axioms Xinghan.Boundary.Palette.reading_shift
#print axioms Xinghan.Boundary.Palette.transport
#print axioms Xinghan.Boundary.Palette.transport_all
#print axioms Xinghan.Boundary.Palette.internal_rank
#print axioms Xinghan.Boundary.supported_rank
#print axioms Xinghan.Boundary.Side.forest_forces
#print axioms Xinghan.Boundary.Side.potential
