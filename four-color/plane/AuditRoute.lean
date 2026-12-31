import TreeRigidGoal
import RimProbeApartGoal

#print axioms FourColor.RealPlane.discretize_to_hypermap
#print axioms FourColor.RealPlane.compactness_extension
#print axioms FourColor.Hypermap.cube_colorable
#print axioms FourColor.Hypermap.evenGenus

#print axioms Xinghan.Kempe.Adj.symm
#print axioms Xinghan.Kempe.flip_flip
#print axioms Xinghan.Kempe.Walk.ends
#print axioms Xinghan.Kempe.Closed.follows
#print axioms Xinghan.Kempe.component_closed
#print axioms Xinghan.Kempe.paint_in
#print axioms Xinghan.Kempe.paint_out
#print axioms Xinghan.Kempe.across
#print axioms Xinghan.Kempe.swap_proper
#print axioms Xinghan.Kempe.paint_free_iff
#print axioms Xinghan.Kempe.single_free_iff
#print axioms Xinghan.Kempe.free_iff_no_link
#print axioms Xinghan.Kempe.insert_iff
#print axioms Xinghan.Kempe.Free.fill
#print axioms Xinghan.Kempe.unique_fill
#print axioms Xinghan.Kempe.break_fill
#print axioms Xinghan.Kempe.Distinct.injective
#print axioms Xinghan.Kempe.opposed_links_disjoint
#print axioms Xinghan.Kempe.four_of_break
#print axioms Xinghan.Kempe.four_or_disjoint
#print axioms Xinghan.Kempe.four_of_noncrossing
#print axioms Xinghan.Kempe.palette_all
#print axioms Xinghan.Kempe.palette_nodup
#print axioms Xinghan.Kempe.three_miss
#print axioms Xinghan.Kempe.three_fill
#print axioms Xinghan.Kempe.four_fill
#print axioms Xinghan.Kempe.Distinct.covers
#print axioms Xinghan.Kempe.Walk.begins
#print axioms Xinghan.Kempe.Walk.append
#print axioms Xinghan.Kempe.reverse_link
#print axioms Xinghan.Kempe.Block.reverse
#print axioms Xinghan.Kempe.block_edge
#print axioms Xinghan.Kempe.CanFree.fill
#print axioms Xinghan.Kempe.five_free_of_break
#print axioms Xinghan.Kempe.five_of_two_breaks
#print axioms Xinghan.Kempe.five_all_blocked
#print axioms Xinghan.Kempe.five_free_iff
#print axioms Xinghan.Kempe.switchAt_proper
#print axioms Xinghan.Kempe.flip_eq_iff
#print axioms Xinghan.Kempe.flip_right
#print axioms Xinghan.Kempe.flip_left
#print axioms Xinghan.Kempe.two_paint_iff
#print axioms Xinghan.Kempe.outside_paint_iff
#print axioms Xinghan.Kempe.link_paint_iff
#print axioms Xinghan.Kempe.link_other_paint_iff
#print axioms Xinghan.Kempe.link_switchAt_iff
#print axioms Xinghan.Kempe.link_other_switchAt_iff
#print axioms Xinghan.Kempe.paint_twice
#print axioms Xinghan.Kempe.switchAt_twice
#print axioms Xinghan.Kempe.switchColoring_twice
#print axioms Xinghan.Kempe.switchColoring_bijective
#print axioms Xinghan.Kempe.relabel_proper
#print axioms Xinghan.Kempe.flip_relabel
#print axioms Xinghan.Kempe.link_relabel_iff
#print axioms Xinghan.Kempe.paint_relabel
#print axioms Xinghan.Kempe.switchAt_relabel
#print axioms Xinghan.Shadow.cycle
#print axioms Xinghan.Shadow.next_at
#print axioms Xinghan.Shadow.reindex
#print axioms Xinghan.Shadow.at_p
#print axioms Xinghan.Shadow.undo
#print axioms Xinghan.Shadow.redo
#print axioms Xinghan.Shadow.dye_inj
#print axioms Xinghan.Shadow.Chart.rim
#print axioms Xinghan.Shadow.Chart.unique
#print axioms Xinghan.Shadow.every_single
#print axioms Xinghan.Shadow.never_double
#print axioms Xinghan.Shadow.covers
#print axioms Xinghan.Shadow.six_bridges
#print axioms Xinghan.Shadow.short_arcs
#print axioms Xinghan.Shadow.apart
#print axioms Xinghan.Shadow.flip_back
#print axioms Xinghan.Shadow.flip_inj
#print axioms Xinghan.Shadow.rev_tau
#print axioms Xinghan.Shadow.tau_rev
#print axioms Xinghan.Shadow.tau_inj
#print axioms Xinghan.Shadow.rev_inj
#print axioms Xinghan.Shadow.rename_inj
#print axioms Xinghan.Shadow.normalize
#print axioms Xinghan.Shadow.Chart.action_at
#print axioms Xinghan.Shadow.Chart.closed
#print axioms Xinghan.Shadow.no_escape
#print axioms Xinghan.Shadow.Run.stuck
#print axioms Xinghan.Shadow.tau_four
#print axioms Xinghan.Shadow.return_five
#print axioms Xinghan.Kempe.residual_closed_iff
#print axioms Xinghan.Kempe.DoubleReady.fill
#print axioms Xinghan.Kempe.five_side_breaks
#print axioms Xinghan.Kempe.double_ready_iff
#print axioms Xinghan.Kempe.five_alternatives
#print axioms Xinghan.Kempe.five_or_clash
#print axioms Xinghan.Kempe.five_double
#print axioms Xinghan.Boundary.Renaming.inj
#print axioms Xinghan.Boundary.exchange_twice
#print axioms Xinghan.Boundary.align_list
#print axioms Xinghan.Boundary.color_mem
#print axioms Xinghan.Boundary.align_iff
#print axioms Xinghan.Boundary.Proper.rename
#print axioms Xinghan.Boundary.glue
#print axioms Xinghan.Boundary.glue_iff
#print axioms Xinghan.Boundary.clique_iff
#print axioms Xinghan.Boundary.realizes_iff
#print axioms Xinghan.Boundary.transfer
#print axioms Xinghan.Boundary.probe_admissible
#print axioms Xinghan.Boundary.onto_of_inj
#print axioms Xinghan.Boundary.probe_iff
#print axioms Xinghan.Boundary.profiles_iff_futures
#print axioms Xinghan.Reduction.rename_at
#print axioms Xinghan.Reduction.rename_off
#print axioms Xinghan.Reduction.selfMinor
#print axioms Xinghan.Reduction.cutMinor
#print axioms Xinghan.Reduction.planarMinor
#print axioms Xinghan.Reduction.fuseMinor
#print axioms Xinghan.Reduction.image_support
#print axioms Xinghan.Reduction.cut_support
#print axioms Xinghan.Reduction.pull_any
#print axioms Xinghan.Reduction.pull_fuse
#print axioms Xinghan.Reduction.restore_any
#print axioms Xinghan.Reduction.restore
#print axioms Xinghan.Reduction.minimal
#print axioms Xinghan.Reduction.Critical.nonempty
#print axioms Xinghan.Reduction.Critical.deleted
#print axioms Xinghan.Reduction.Critical.singles
#print axioms Xinghan.Reduction.allColors
#print axioms Xinghan.Reduction.palette_nd
#print axioms Xinghan.Reduction.Critical.saturated
#print axioms Xinghan.Reduction.Critical.covers
#print axioms Xinghan.Reduction.keep_cover
#print axioms Xinghan.Reduction.four_slots
#print axioms Xinghan.Reduction.fifth_slot
#print axioms Xinghan.Reduction.Critical.min_five
#print axioms Xinghan.Reduction.Critical.no_double
#print axioms Xinghan.Reduction.Critical.linked
#print axioms Xinghan.Euler.mem_neighbors
#print axioms Xinghan.Euler.neighbors_nodup
#print axioms Xinghan.Euler.neighbors_length
#print axioms Xinghan.Euler.counts_iff_edges
#print axioms Xinghan.Euler.degreeSum_bound
#print axioms Xinghan.Euler.sum_lower
#print axioms Xinghan.Euler.degreeSum_lt
#print axioms Xinghan.Euler.low_of_sum
#print axioms Xinghan.Euler.low
#print axioms Xinghan.Reduction.repeat_of_small
#print axioms Xinghan.Reduction.double_iff
#print axioms Xinghan.Reduction.four_of_low
#print axioms Xinghan.Reduction.low_of_budget
#print axioms Xinghan.Reduction.Critical.no_split
#print axioms Xinghan.Reduction.reduce_five
#print axioms Xinghan.Reduction.counted_iff
#print axioms Xinghan.Reduction.planar_iff
#print axioms Xinghan.Reduction.target_iff
#print axioms Xinghan.Reduction.conditional_four_color
#print axioms Xinghan.Reduction.Folded.first
#print axioms Xinghan.Reduction.Folded.more
#print axioms Xinghan.Reduction.undirect
#print axioms Xinghan.Reduction.fold_walk
#print axioms Xinghan.Reduction.stop_before
#print axioms Xinghan.Reduction.promote
#print axioms Xinghan.Reduction.lift_walk
#print axioms Xinghan.Reduction.crossed_wheel_k5
#print axioms Xinghan.Reduction.four_noncrossing
#print axioms Xinghan.Reduction.rename_walk
#print axioms Xinghan.Reduction.five_noncrossing
#print axioms Xinghan.Reduction.reverse_walk
#print axioms Xinghan.Reduction.five_noncrossing_both
#print axioms Xinghan.Reduction.color_of_fill
#print axioms Xinghan.Reduction.four_positions
#print axioms Xinghan.Reduction.colorable_or_hub
#print axioms Xinghan.Reduction.Critical.hub_blocked
#print axioms Xinghan.Reduction.Critical.hub_witness
#print axioms Xinghan.Reduction.edge_blocks_across
#print axioms Xinghan.Reduction.consecutive_chord_gap
#print axioms Xinghan.Reduction.turn_five_rim
#print axioms Xinghan.Reduction.Critical.hub_either
#print axioms Xinghan.Fixed.jump_inj
#print axioms Xinghan.Fixed.Wheel.view
#print axioms Xinghan.Fixed.Wheel.spoke
#print axioms Xinghan.Fixed.Wheel.edge
#print axioms Xinghan.Fixed.has_merge
#print axioms Xinghan.Fixed.chart_at
#print axioms Xinghan.Fixed.chart_ink
#print axioms Xinghan.Fixed.chart_unique
#print axioms Xinghan.Fixed.move_twice
#print axioms Xinghan.Fixed.move_good
#print axioms Xinghan.Fixed.collision_wins
#print axioms Xinghan.Fixed.boundary_block
#print axioms Xinghan.Fixed.move_chart
#print axioms Xinghan.OrbitCount.size_le
#print axioms Xinghan.OrbitCount.equal_size
#print axioms Xinghan.OrbitCount.mem_fiber
#print axioms Xinghan.OrbitCount.below_next
#print axioms Xinghan.OrbitCount.cyclic_sizes
#print axioms Xinghan.OrbitCount.cycle_equal
#print axioms Xinghan.OrbitCount.cycle_count
#print axioms Xinghan.OrbitCount.cycle_dvd
#print axioms Xinghan.OrbitCount.unique_cover
#print axioms Xinghan.OrbitCount.finite_parts
#print axioms Xinghan.OrbitCount.finite_of_determined
#print axioms Xinghan.OrbitCount.finite_supported
#print axioms Xinghan.OrbitCount.finite_on
#print axioms Xinghan.Fixed.finite_states
#print axioms Xinghan.Fixed.in_table
#print axioms Xinghan.Fixed.block_in_table
#print axioms Xinghan.Fixed.onGraph_twice
#print axioms Xinghan.Fixed.root_spec
#print axioms Xinghan.Fixed.actual
#print axioms Xinghan.Fixed.tick_read
#print axioms Xinghan.Fixed.tick_inj
#print axioms Xinghan.Fixed.index_lt
#print axioms Xinghan.Fixed.index_jump
#print axioms Xinghan.Fixed.index_zero
#print axioms Xinghan.Fixed.phase_advance
#print axioms Xinghan.Fixed.equal_diagonals
#print axioms Xinghan.Fixed.count_diagonals
#print axioms Xinghan.Return.run_add
#print axioms Xinghan.Return.run_head
#print axioms Xinghan.Return.run_inj
#print axioms Xinghan.Return.return_bounded
#print axioms Xinghan.Return.inkIndex_tau
#print axioms Xinghan.Return.index_inj
#print axioms Xinghan.Return.inkIndex_inj
#print axioms Xinghan.Return.position_phase
#print axioms Xinghan.Return.label_phase
#print axioms Xinghan.Return.position_iff
#print axioms Xinghan.Return.label_iff
#print axioms Xinghan.Return.read_run
#print axioms Xinghan.Return.same_chart_iff
#print axioms Xinghan.Return.boundary_iff
#print axioms Xinghan.Return.full_dvd
#print axioms Xinghan.Return.full_bounded
#print axioms Xinghan.Return.full_return

#print axioms Xinghan.Plane.block_eq
#print axioms Xinghan.Plane.block_surj
#print axioms Xinghan.Plane.count_parts
#print axioms Xinghan.Plane.lift_path
#print axioms Xinghan.Plane.section_right
#print axioms Xinghan.Plane.section_at
#print axioms Xinghan.Plane.separate
#print axioms Xinghan.Plane.next_state
#print axioms Xinghan.Plane.project_path
#print axioms Xinghan.Plane.by_labels
#print axioms Xinghan.Plane.stay
#print axioms Xinghan.Plane.more_orbits
#print axioms Xinghan.Plane.return_two
#print axioms Xinghan.Plane.return_three
#print axioms Xinghan.Plane.Moves.liftStep
#print axioms Xinghan.Plane.Moves.many
#print axioms Xinghan.Plane.Moves.no_drift
#print axioms Xinghan.Plane.Moves.integrate
#print axioms Xinghan.Plane.Moves.destination
#print axioms Xinghan.Plane.Tait.apart
#print axioms Xinghan.Plane.flat_spin
#print axioms Xinghan.Plane.integrate_tait
#print axioms Xinghan.Plane.derive_tait
#print axioms Xinghan.Plane.tait_iff
#print axioms Xinghan.Plane.walk_value
#print axioms Xinghan.Plane.zero_lap
#print axioms Xinghan.Plane.decode_nonzero
#print axioms Xinghan.Plane.code_ne
#print axioms Xinghan.Plane.code_step
#print axioms Xinghan.Plane.triple_cycle
#print axioms Xinghan.Plane.triple_update
#print axioms Xinghan.Plane.turn_flat
#print axioms Xinghan.Plane.signs_tait
#print axioms Xinghan.Plane.tait_signs
#print axioms Xinghan.Plane.signs_iff
#print axioms Xinghan.Plane.finite_iff
#print axioms Xinghan.Plane.real_plane_of_signs
#print axioms Xinghan.Plane.above
#print axioms Xinghan.Plane.at_most
#print axioms Xinghan.Plane.count_flat
#print axioms Xinghan.Plane.together
#print axioms Xinghan.Plane.count_split
#print axioms Xinghan.Plane.total_shift
#print axioms Xinghan.Plane.charge_step
#print axioms Xinghan.Plane.charge_eq
#print axioms Xinghan.Plane.no_branch
#print axioms Xinghan.Plane.three_reached
#print axioms Xinghan.Plane.full_branch
#print axioms Xinghan.Plane.defect_at
#print axioms Xinghan.Plane.branch_count
#print axioms Xinghan.Plane.components_branch
#print axioms Xinghan.Plane.arrows_count
#print axioms Xinghan.Plane.branched_euler
#print axioms Xinghan.Plane.branch_formula
#print axioms Xinghan.Plane.defects_iff
#print axioms Xinghan.Plane.repair_one
#print axioms Xinghan.Plane.plane_two
#print axioms Xinghan.Plane.three_tait
#print axioms Xinghan.Plane.three_plain
#print axioms Xinghan.Plane.frame_of_plane
#print axioms Xinghan.Plane.Frame.colour
#print axioms Xinghan.Plane.Frame.fixed
#print axioms Xinghan.Plane.Frame.adjacent
#print axioms Xinghan.Plane.two_apart
#print axioms Xinghan.Plane.rotation_code
#print axioms Xinghan.Plane.rotation_add
#print axioms Xinghan.Plane.rotation_fix
#print axioms Xinghan.Plane.rotation_cycle
#print axioms Xinghan.Plane.duplicate_cancels
#print axioms Xinghan.Plane.Frame.edge_const
#print axioms Xinghan.Plane.Frame.face_const
#print axioms Xinghan.Plane.Frame.node_const
#print axioms Xinghan.Plane.Frame.global
#print axioms Xinghan.Plane.Frame.agree
#print axioms Xinghan.Plane.Frame.center
#print axioms Xinghan.Plane.two_nonzero
#print axioms Xinghan.Plane.Pins.back
#print axioms Xinghan.Plane.Pins.third
#print axioms Xinghan.Plane.Flux.live
#print axioms Xinghan.Plane.Flux.turns
#print axioms Xinghan.Plane.Flux.arrows
#print axioms Xinghan.Plane.Pins.constant_on
#print axioms Xinghan.Plane.pinned_sum
#print axioms Xinghan.Plane.free_sum
#print axioms Xinghan.Plane.pin_charge
#print axioms Xinghan.Plane.pins_signs
#print axioms Xinghan.Plane.colour_pins
#print axioms Xinghan.Plane.delta_rev
#print axioms Xinghan.Plane.delta_void
#print axioms Xinghan.Plane.delta_around
#print axioms Xinghan.Plane.delta_at_blank
#print axioms Xinghan.Plane.chosen
#print axioms Xinghan.Plane.behind
#print axioms Xinghan.Plane.third_colour
#print axioms Xinghan.Plane.oriented
#print axioms Xinghan.Plane.sum_around_blank
#print axioms Xinghan.Plane.balanced_polar
#print axioms Xinghan.Plane.pin_iff
#print axioms Xinghan.Plane.gate_base
#print axioms Xinghan.Plane.gate_face
#print axioms Xinghan.Plane.gate_sym
#print axioms Xinghan.Plane.anchor_eq
#print axioms Xinghan.Plane.along
#print axioms Xinghan.Plane.reach_face
#print axioms Xinghan.Plane.offer_at
#print axioms Xinghan.Plane.offer_pins
#print axioms Xinghan.Plane.keep_path
#print axioms Xinghan.Plane.start_here
#print axioms Xinghan.Plane.keep
#print axioms Xinghan.Plane.step_all
#print axioms Xinghan.Plane.region_spec
#print axioms Xinghan.Plane.spanning_pins
#print axioms Xinghan.Plane.pair_join
#print axioms Xinghan.Plane.diff_sum
#print axioms Xinghan.Plane.Trace.join
#print axioms Xinghan.Plane.Trace.across
#print axioms Xinghan.Plane.path_trace
#print axioms Xinghan.Plane.binary_flat
#print axioms Xinghan.Plane.single_switch
#print axioms Xinghan.Plane.forest_assignment
#print axioms Xinghan.Plane.bit_live
#print axioms Xinghan.Plane.bit_opp
#print axioms Xinghan.Plane.seed_iff
#print axioms Xinghan.Plane.seed_flux
#print axioms Xinghan.Plane.first_flux
#print axioms Xinghan.Plane.first_placement
#print axioms Xinghan.Plane.isolated_errors
#print axioms Xinghan.Plane.goal_iff
#print axioms Xinghan.Plane.real_plane_of_balance
#print axioms Xinghan.Plane.Live.set
#print axioms Xinghan.Plane.vary_sum
#print axioms Xinghan.Plane.vary_scale
#print axioms Xinghan.Plane.mixed_sum
#print axioms Xinghan.Plane.mixed_scale
#print axioms Xinghan.Plane.mixed_witness
#print axioms Xinghan.Plane.mixed_zero
#print axioms Xinghan.Plane.alternate
#print axioms Xinghan.Plane.update_detect
#print axioms Xinghan.Plane.detect_on
#print axioms Xinghan.Plane.mixed_exact
#print axioms Xinghan.Plane.cuts_map
#print axioms Xinghan.Plane.cuts_eq
#print axioms Xinghan.Plane.mixed_cuts
#print axioms Xinghan.Plane.telescoping
#print axioms Xinghan.Plane.product_step
#print axioms Xinghan.Plane.restrict_term
#print axioms Xinghan.Plane.mixed_permanent
#print axioms Xinghan.Plane.vary_dot
#print axioms Xinghan.Plane.affine_good
#print axioms Xinghan.Plane.one_row
#print axioms Xinghan.Plane.tops
#print axioms Xinghan.Plane.test_length
#print axioms Xinghan.Plane.test_good
#print axioms Xinghan.Plane.test_correct
#print axioms Xinghan.Plane.top_test
#print axioms Xinghan.Plane.prescribe
#print axioms Xinghan.Plane.realize
#print axioms Xinghan.Plane.coefficient_iff
#print axioms Xinghan.Plane.units
#print axioms Xinghan.Plane.sign_inverse
#print axioms Xinghan.Plane.same_support
#print axioms Xinghan.Plane.vary_flux
#print axioms Xinghan.Plane.bond_sym
#print axioms Xinghan.Plane.switch_grouped
#print axioms Xinghan.Plane.Flux.support
#print axioms Xinghan.Plane.ratio_step
#print axioms Xinghan.Plane.reach_flux
#print axioms Xinghan.Plane.sum_scale
#print axioms Xinghan.Plane.read_matrix
#print axioms Xinghan.Plane.arrow_prescribe
#print axioms Xinghan.Plane.face_entry
#print axioms Xinghan.Plane.balance_list
#print axioms Xinghan.Plane.leave_one
#print axioms Xinghan.Plane.certified_colour
#print axioms Xinghan.Plane.test_fibre
#print axioms Xinghan.Plane.listed
#print axioms Xinghan.Plane.detect_balance
#print axioms Xinghan.Plane.detected_iff
#print axioms Xinghan.Plane.alternating_nodes
#print axioms Xinghan.Plane.triple_laps
#print axioms Xinghan.Plane.lengths_in_threes
#print axioms Xinghan.Plane.single_hub
#print axioms Xinghan.Plane.two_products
#print axioms Xinghan.Plane.two_hubs
#print axioms Xinghan.Plane.wave_sum
#print axioms Xinghan.Plane.gain_rule
#print axioms Xinghan.Plane.gain_live
#print axioms Xinghan.Plane.wave_mod
#print axioms Xinghan.Plane.dot_add_left
#print axioms Xinghan.Plane.dot_add_right
#print axioms Xinghan.Plane.dot_sub_right
#print axioms Xinghan.Plane.probe_axis
#print axioms Xinghan.Plane.translate_sum
#print axioms Xinghan.Plane.orthogonal
#print axioms Xinghan.Plane.echo_step
#print axioms Xinghan.Plane.empty_echo
#print axioms Xinghan.Plane.all_echoes
#print axioms Xinghan.Plane.echo_child
#print axioms Xinghan.Plane.result_add
#print axioms Xinghan.Plane.pulse_on
#print axioms Xinghan.Plane.pulse_off
#print axioms Xinghan.Plane.basis_response
#print axioms Xinghan.Plane.Exactly.cons
#print axioms Xinghan.Plane.echo_recover
#print axioms Xinghan.Plane.frozen_recover
#print axioms Xinghan.Plane.phase_unit
#print axioms Xinghan.Plane.phase_neg
#print axioms Xinghan.Plane.visibility_unit
#print axioms Xinghan.Plane.reversal
#print axioms Xinghan.Plane.unique_dual
#print axioms Xinghan.Plane.dual_prescribe
#print axioms Xinghan.Plane.dual_colour
#print axioms Xinghan.Plane.dot_reciprocity
#print axioms Xinghan.Plane.closed_echo
#print axioms Xinghan.Plane.closed_balance
#print axioms Xinghan.Plane.phase_live
#print axioms Xinghan.Plane.seen_iff
#print axioms Xinghan.Plane.phase_flip
#print axioms Xinghan.Plane.relative_sign
#print axioms Xinghan.Plane.coherent_total
#print axioms Xinghan.Plane.digit_split
#print axioms Xinghan.Plane.digit_join
#print axioms Xinghan.Plane.digit_disagree
#print axioms Xinghan.Plane.digit_ternary
#print axioms Xinghan.Plane.probes_sub
#print axioms Xinghan.Plane.probes_neg
#print axioms Xinghan.Plane.parity_reform
#print axioms Xinghan.Plane.parity_total
#print axioms Xinghan.Plane.parity_balance
#print axioms Xinghan.Plane.in_window
#print axioms Xinghan.Plane.extend_window
#print axioms Xinghan.Plane.forced_odd
#print axioms Xinghan.Plane.parity_colour
#print axioms Xinghan.Plane.choose_pair
#print axioms Xinghan.Plane.make_live
#print axioms Xinghan.Plane.view_response
#print axioms Xinghan.Plane.one_payment
#print axioms Xinghan.Plane.affix
#print axioms Xinghan.Plane.pair_payment
#print axioms Xinghan.Plane.pay_all
#print axioms Xinghan.Plane.pay_frozen
#print axioms Xinghan.Plane.low_line
#print axioms Xinghan.Plane.low_pair
#print axioms Xinghan.Plane.ladder_size
#print axioms Xinghan.Plane.ladder_pay
#print axioms Xinghan.Plane.staircase_prescribe
#print axioms Xinghan.Plane.staircase_colour
#print axioms Xinghan.Plane.early_reading
#print axioms Xinghan.Plane.ladder_persists
#print axioms Xinghan.Plane.force_next_digit
#print axioms Xinghan.Plane.dot_pulse
#print axioms Xinghan.Plane.add_pair
#print axioms Xinghan.Plane.swap_inj
#print axioms Xinghan.Plane.cross_swap
#print axioms Xinghan.Plane.inside_along
#print axioms Xinghan.Plane.separate_zero
#print axioms Xinghan.Plane.outside_colouring
#print axioms Xinghan.Plane.maintain_inside
#print axioms Xinghan.Plane.keep_swap
#print axioms Xinghan.Plane.new_inside
#print axioms Xinghan.Plane.in_patch
#print axioms Xinghan.Plane.all_inside
#print axioms Xinghan.Plane.anchored_patch
#print axioms Xinghan.Plane.basic_origins
#print axioms Xinghan.Plane.spanning_iff
#print axioms Xinghan.Plane.face_origins
#print axioms Xinghan.Plane.chosen_origin
#print axioms Xinghan.Plane.pinned_iff
#print axioms Xinghan.Plane.forest_goal
#print axioms Xinghan.Plane.real_plane_of_forest
#print axioms Xinghan.Plane.link_sym
#print axioms Xinghan.Plane.end_block
#print axioms Xinghan.Plane.constant_ends
#print axioms Xinghan.Plane.xor_shift
#print axioms Xinghan.Plane.xor_restore
#print axioms Xinghan.Plane.xor_both
#print axioms Xinghan.Plane.forest_euler
#print axioms Xinghan.Plane.remains_independent
#print axioms Xinghan.Plane.count_predicate
#print axioms Xinghan.Plane.edge_budget
#print axioms Xinghan.Plane.split_vertices
#print axioms Xinghan.Plane.component_transfer
#print axioms Xinghan.Plane.side_flag
#print axioms Xinghan.Plane.same_site
#print axioms Xinghan.Plane.same_side
#print axioms Xinghan.Plane.two_flags
#print axioms Xinghan.Plane.mobile_iff
#print axioms Xinghan.Plane.on_sites
#print axioms Xinghan.Plane.mobile_forest
#print axioms Xinghan.Plane.mobile_euler
#print axioms Xinghan.Plane.mobile_transfer
#print axioms Xinghan.Plane.active_iff
#print axioms Xinghan.Plane.tribe_onto
#print axioms Xinghan.Plane.tribe_at_node
#print axioms Xinghan.Plane.tribe_grouped
#print axioms Xinghan.Plane.read_scaled
#print axioms Xinghan.Plane.scale_faithful
#print axioms Xinghan.Plane.read_ratio
#print axioms Xinghan.Plane.scale_complete
#print axioms Xinghan.Plane.two_sides
#print axioms Xinghan.Plane.split_sides
#print axioms Xinghan.Plane.tribe_budget
#print axioms Xinghan.Plane.connected_budget
#print axioms Xinghan.Plane.choices_count
#print axioms Xinghan.Plane.forest_mass
#print axioms Xinghan.Plane.exact_controls
#print axioms Xinghan.Plane.equalities_needed
#print axioms Xinghan.Plane.zero_alone
#print axioms Xinghan.Plane.three_same
#print axioms Xinghan.Plane.signed_zero
#print axioms Xinghan.Plane.blend_live
#print axioms Xinghan.Plane.blend_dot
#print axioms Xinghan.Plane.Quiet.blend
#print axioms Xinghan.Plane.axis_left
#print axioms Xinghan.Plane.axis_right
#print axioms Xinghan.Plane.corner_through
#print axioms Xinghan.Plane.every_sheet_fails
#print axioms Xinghan.Plane.projection_iff
#print axioms Xinghan.Plane.blend_solves
#print axioms Xinghan.Plane.span_obstruction
#print axioms Xinghan.Plane.avoid_two
#print axioms Xinghan.Plane.row_split
#print axioms Xinghan.Plane.row_equal
#print axioms Xinghan.Plane.first_row
#print axioms Xinghan.Plane.SquareExit.swapRows
#print axioms Xinghan.Plane.SquareExit.transpose
#print axioms Xinghan.Plane.square_exit
#print axioms Xinghan.Plane.plus_or_minus
#print axioms Xinghan.Plane.cover_square
#print axioms Xinghan.Plane.axes_ok
#print axioms Xinghan.Plane.offset_exit
#print axioms Xinghan.Plane.Quiet.add
#print axioms Xinghan.Plane.fourth_exit
#print axioms Xinghan.Plane.tilted_sub
#print axioms Xinghan.Plane.offsets_distinct
#print axioms Xinghan.Plane.collision_solves
#print axioms Xinghan.Plane.distinct_bills
#print axioms Xinghan.Plane.two_rows
#print axioms Xinghan.Plane.quiet_iff
#print axioms Xinghan.Plane.quiet_solution
#print axioms Xinghan.Plane.frame_colour
#print axioms Xinghan.Plane.frame_barrier
#print axioms Xinghan.Plane.frame_tests
#print axioms Xinghan.Plane.six_solve
#print axioms Xinghan.Plane.pair_product
#print axioms Xinghan.Plane.common_witness
#print axioms Xinghan.Plane.six_no_live
#print axioms Xinghan.Plane.pay_except
#print axioms Xinghan.Plane.three_pins
#print axioms Xinghan.Plane.hue_neg
#print axioms Xinghan.Plane.paint_live
#print axioms Xinghan.Plane.flow_triple
#print axioms Xinghan.Plane.third_hue
#print axioms Xinghan.Plane.first_hue
#print axioms Xinghan.Plane.rotate_sum
#print axioms Xinghan.Plane.paint_balance
#print axioms Xinghan.Plane.paint_tait
#print axioms Xinghan.Plane.from_five
#print axioms Xinghan.Plane.exclude_zero
#print axioms Xinghan.Plane.inject_four
#print axioms Xinghan.Plane.three_of_four
#print axioms Xinghan.Plane.slope_opposite
#print axioms Xinghan.Plane.Five.back
#print axioms Xinghan.Plane.Five.third
#print axioms Xinghan.Plane.Five.next
#print axioms Xinghan.Plane.flow_gradient
#print axioms Xinghan.Plane.opposite_match
#print axioms Xinghan.Plane.five_iff
#print axioms Xinghan.Plane.last_step
#print axioms Xinghan.Plane.extend_steps
#print axioms Xinghan.Plane.paths_count
#print axioms Xinghan.Plane.as_path
#print axioms Xinghan.Plane.backward
#print axioms Xinghan.Plane.unroll_steps
#print axioms Xinghan.Plane.never_reversed
#print axioms Xinghan.Plane.forward_compare
#print axioms Xinghan.Plane.reverse_same
#print axioms Xinghan.Plane.along_join
#print axioms Xinghan.Plane.lane_refl
#print axioms Xinghan.Plane.lane_apart
#print axioms Xinghan.Plane.lane_mem
#print axioms Xinghan.Plane.lane_same
#print axioms Xinghan.Plane.lane_turn
#print axioms Xinghan.Plane.start_eq
#print axioms Xinghan.Plane.start_forward
#print axioms Xinghan.Plane.prefer_exists
#print axioms Xinghan.Plane.reference_mem
#print axioms Xinghan.Plane.reference_eq
#print axioms Xinghan.Plane.gate_same
#print axioms Xinghan.Plane.gate_turn
#print axioms Xinghan.Plane.gate_start
#print axioms Xinghan.Plane.choose_ports
#print axioms Xinghan.Plane.ports_agree
#print axioms Xinghan.Plane.parity_reading
#print axioms Xinghan.Plane.parity_ports
#print axioms Xinghan.Plane.partner_value
#print axioms Xinghan.Plane.linked_pair
#print axioms Xinghan.Plane.partner_repeats
#print axioms Xinghan.Plane.port_turn
#print axioms Xinghan.Plane.port_diff
#print axioms Xinghan.Plane.five_lanes
#print axioms Xinghan.Plane.flips5
#print axioms Xinghan.Plane.five_rhythm
#print axioms Xinghan.Plane.one_cycle
#print axioms Xinghan.Plane.partner_picked
#print axioms Xinghan.Plane.at_pair
#print axioms Xinghan.Plane.exactly_one
#print axioms Xinghan.Plane.closed_port
#print axioms Xinghan.Plane.keep_yes
#print axioms Xinghan.Plane.keep_only
#print axioms Xinghan.Plane.port_recover
#print axioms Xinghan.Plane.port_from_match
#print axioms Xinghan.Plane.matched_iff
#print axioms Xinghan.Plane.lanes_iff
#print axioms Xinghan.Plane.hit_flip
#print axioms Xinghan.Plane.intensity_flip
#print axioms Xinghan.Plane.local_transfer
#print axioms Xinghan.Plane.frequent_rotate
#print axioms Xinghan.Plane.two_equal_transfer
#print axioms Xinghan.Plane.voice_turn
#print axioms Xinghan.Plane.voice_hit
#print axioms Xinghan.Plane.node_transfer
#print axioms Xinghan.Plane.at_site
#print axioms Xinghan.Plane.cubic_flags
#print axioms Xinghan.Plane.cubic_sum
#print axioms Xinghan.Plane.sum_divergence
#print axioms Xinghan.Plane.internal_cancel
#print axioms Xinghan.Plane.cut_formula
#print axioms Xinghan.Plane.count_hits
#print axioms Xinghan.Plane.five_cut
#print axioms Xinghan.Plane.all_balanced
#print axioms Xinghan.Plane.one_two_weights
#print axioms Xinghan.Plane.two_one_weights
#print axioms Xinghan.Plane.border_one
#print axioms Xinghan.Plane.border_two
#print axioms Xinghan.Plane.even_five_goal
#print axioms Xinghan.Plane.real_plane_of_five
#print axioms Xinghan.Plane.bad_passage
#print axioms Xinghan.Plane.tag_injective
#print axioms Xinghan.Plane.cyclic_flat
#print axioms Xinghan.Plane.colour_cyclic
#print axioms Xinghan.Plane.long_neg
#print axioms Xinghan.Plane.shrink_live
#print axioms Xinghan.Plane.shrink_edge
#print axioms Xinghan.Plane.shrink_pair
#print axioms Xinghan.Plane.repeat_balance
#print axioms Xinghan.Plane.at_long_or_short
#print axioms Xinghan.Plane.half_flow
#print axioms Xinghan.Plane.half_colour
#print axioms Xinghan.Plane.forced_start
#print axioms Xinghan.Plane.rhythm_pair
#print axioms Xinghan.Plane.rhythm_pass
#print axioms Xinghan.Plane.long_match
#print axioms Xinghan.Plane.long_colour
#print axioms Xinghan.Plane.small_arc_live
#print axioms Xinghan.Plane.reduce_four
#print axioms Xinghan.Plane.unwrap_clock
#print axioms Xinghan.Plane.no_local_wrap
#print axioms Xinghan.Plane.on_clock
#print axioms Xinghan.Plane.slot4_diff
#print axioms Xinghan.Plane.clock_iff
#print axioms Xinghan.Plane.tick_residue
#print axioms Xinghan.Plane.tick_bit
#print axioms Xinghan.Plane.tick_full
#print axioms Xinghan.Plane.far5
#print axioms Xinghan.Plane.tick_near
#print axioms Xinghan.Plane.ten_join
#print axioms Xinghan.Plane.ten_split
#print axioms Xinghan.Plane.split_short_iff
#print axioms Xinghan.Plane.long_companion
#print axioms Xinghan.Plane.long_minority
#print axioms Xinghan.Plane.off_repeat
#print axioms Xinghan.Plane.swap_edge
#print axioms Xinghan.Plane.swap_node
#print axioms Xinghan.Plane.swap_short
#print axioms Xinghan.Plane.swap_lone
#print axioms Xinghan.Plane.swap_partner
#print axioms Xinghan.Plane.port_value
#print axioms Xinghan.Plane.entry_closed
#print axioms Xinghan.Plane.long_trace
#print axioms Xinghan.Plane.split_long
#print axioms Xinghan.Plane.short_lit
#print axioms Xinghan.Plane.half_split
#print axioms Xinghan.Plane.same_five
#print axioms Xinghan.Plane.short_goal
#print axioms Xinghan.Plane.clock_goal
#print axioms Xinghan.Plane.real_plane_of_clock
#print axioms Xinghan.Plane.bad_long
#print axioms Xinghan.Plane.separated_cast
#print axioms Xinghan.Plane.flat_dial
#print axioms Xinghan.Plane.integral_potential
#print axioms Xinghan.Plane.lift_clock
#print axioms Xinghan.Plane.exact_short
#print axioms Xinghan.Plane.join_journey
#print axioms Xinghan.Plane.journey_bound
#print axioms Xinghan.Plane.bounded_journeys
#print axioms Xinghan.Plane.unweight_both
#print axioms Xinghan.Plane.journey_exists
#print axioms Xinghan.Plane.journey_potential
#print axioms Xinghan.Plane.street_bound
#print axioms Xinghan.Plane.street_paths
#print axioms Xinghan.Plane.unit_cases
#print axioms Xinghan.Plane.unit_permits
#print axioms Xinghan.Plane.short_return
#print axioms Xinghan.Plane.increasing_iff
#print axioms Xinghan.Plane.minty_iff
#print axioms Xinghan.Plane.minty_colour
#print axioms Xinghan.Plane.minty_goal_iff
#print axioms Xinghan.Plane.tariff_shift
#print axioms Xinghan.Plane.rescale_minty
#print axioms Xinghan.Plane.arc_progress
#print axioms Xinghan.Plane.short_to_minty
#print axioms Xinghan.Plane.into_step
#print axioms Xinghan.Plane.into_face
#print axioms Xinghan.Plane.at_one
#print axioms Xinghan.Plane.not_at_four
#print axioms Xinghan.Plane.rising_rule
#print axioms Xinghan.Plane.no_pass_minty
#print axioms Xinghan.Plane.direct_slope
#print axioms Xinghan.Plane.passage_rise
#print axioms Xinghan.Plane.fixed_zero
#print axioms Xinghan.Plane.reaches_zero
#print axioms Xinghan.Plane.one_side
#print axioms Xinghan.Plane.zeros_after
#print axioms Xinghan.Plane.discharge_zero
#print axioms Xinghan.Plane.least_zero
#print axioms Xinghan.Plane.self_passage
#print axioms Xinghan.Plane.relabel_passage
#print axioms Xinghan.Plane.use_drawing
#print axioms Xinghan.Plane.fewer_edges
#print axioms Xinghan.Plane.flip_skip
#print axioms Xinghan.Plane.drawing_face
#print axioms Xinghan.Plane.cheapest
#print axioms Xinghan.Plane.bypass
#print axioms Xinghan.Plane.needed
#print axioms Xinghan.Plane.all_live
#print axioms Xinghan.Plane.no_parallel
#print axioms Xinghan.Plane.fuse_here
#print axioms Xinghan.Plane.fuse_there
#print axioms Xinghan.Plane.to_merged
#print axioms Xinghan.Plane.away_merged
#print axioms Xinghan.Plane.quotient_undirected
#print axioms Xinghan.Plane.merged_faces
#print axioms Xinghan.Plane.collapse_drawing
#print axioms Xinghan.Plane.collapse_edge
#print axioms Xinghan.Plane.friend_mem
#print axioms Xinghan.Plane.count_bundles
#print axioms Xinghan.Plane.count_links
#print axioms Xinghan.Plane.orbit_three
#print axioms Xinghan.Plane.simple_edge
#print axioms Xinghan.Plane.return_label
#print axioms Xinghan.Plane.label_in_set
#print axioms Xinghan.Plane.no_isolated_face
#print axioms Xinghan.Plane.node_bound
#print axioms Xinghan.Plane.face_bound
#print axioms Xinghan.Plane.plane_density
#print axioms Xinghan.Plane.low_vertex
#print axioms Xinghan.Plane.nonadjacent_five
#print axioms Xinghan.Plane.omit_smaller
#print axioms Xinghan.Plane.pinch_eq
#print axioms Xinghan.Plane.pinch_keeps
#print axioms Xinghan.Plane.pinch_in
#print axioms Xinghan.Plane.two_reductions
#print axioms Xinghan.Plane.restore_vertex
#print axioms Xinghan.Plane.fresh_name
#print axioms Xinghan.Plane.repeat_neighbour
#print axioms Xinghan.Plane.save_one
#print axioms Xinghan.Plane.save_zero
#print axioms Xinghan.Plane.plane_five
#print axioms Xinghan.Plane.dual_drawing
#print axioms Xinghan.Plane.dual_neighbours
#print axioms Xinghan.Plane.start_five
#print axioms Xinghan.Plane.start_extremal
#print axioms Xinghan.Plane.descend_net
#print axioms Xinghan.Plane.net_nonempty
#print axioms Xinghan.Plane.on_omission
#print axioms Xinghan.Plane.on_identification
#print axioms Xinghan.Plane.at_least_four
#print axioms Xinghan.Plane.cover_four
#print axioms Xinghan.Plane.gap_four
#print axioms Xinghan.Plane.at_least_five
#print axioms Xinghan.Plane.critical_five
#print axioms Xinghan.Plane.critical_many
#print axioms Xinghan.Plane.names_failure
#print axioms Xinghan.Plane.total_links
#print axioms Xinghan.Plane.charge_budget
#print axioms Xinghan.Plane.twelve_sites
#print axioms Xinghan.Plane.numbered
#print axioms Xinghan.Plane.read_faces
#print axioms Xinghan.Plane.single_test
#print axioms Xinghan.Plane.make_single
#print axioms Xinghan.Plane.lock_order
#print axioms Xinghan.Plane.recorded_data
#print axioms Xinghan.Plane.doors_suffice
#print axioms Xinghan.Plane.name_change
#print axioms Xinghan.Plane.actual_exit
#print axioms Xinghan.Plane.door_iff
#print axioms Xinghan.Plane.real_plane_of_doors
#print axioms Xinghan.Plane.match_names
#print axioms Xinghan.Plane.clique_names
#print axioms Xinghan.Plane.clique_barrier
#print axioms Xinghan.Plane.here_gather
#print axioms Xinghan.Plane.away_gather
#print axioms Xinghan.Plane.gather_more
#print axioms Xinghan.Plane.gather_seed
#print axioms Xinghan.Plane.grow_group
#print axioms Xinghan.Plane.gather_component
#print axioms Xinghan.Plane.attach_all
#print axioms Xinghan.Plane.no_clique_four
#print axioms Xinghan.Plane.no_fan_triangle
#print axioms Xinghan.Plane.star_drawn
#print axioms Xinghan.Plane.star_repeats
#print axioms Xinghan.Plane.star_capacity
#print axioms Xinghan.Plane.local_ring
#print axioms Xinghan.Plane.full_add
#print axioms Xinghan.Plane.void_add
#print axioms Xinghan.Plane.ring_triangle
#print axioms Xinghan.Plane.ring_third
#print axioms Xinghan.Plane.far_from_iff
#print axioms Xinghan.Plane.split_ring
#print axioms Xinghan.Plane.toward_pair
#print axioms Xinghan.Plane.rim_order
#print axioms Xinghan.Plane.mix_valid
#print axioms Xinghan.Plane.mix_absent
#print axioms Xinghan.Plane.mix_forced
#print axioms Xinghan.Plane.mix_iff
#print axioms Xinghan.Plane.pair_exact
#print axioms Xinghan.Plane.all_threads
#print axioms Xinghan.Plane.threads_suffice
#print axioms Xinghan.Plane.colours_of_signs
#print axioms Xinghan.Plane.thread_iff
#print axioms Xinghan.Plane.real_plane_of_threads
#print axioms Xinghan.Plane.along_back
#print axioms Xinghan.Plane.along_more
#print axioms Xinghan.Plane.gather_keep
#print axioms Xinghan.Plane.shrink_path
#print axioms Xinghan.Plane.exclude_five
#print axioms Xinghan.Plane.fixed_edge
#print axioms Xinghan.Plane.square_pass
#print axioms Xinghan.Plane.pass_fifth
#print axioms Xinghan.Plane.pentagon_crossing
#print axioms Xinghan.Plane.change_first
#print axioms Xinghan.Plane.change_fixed
#print axioms Xinghan.Plane.peer_step
#print axioms Xinghan.Plane.swap_collision
#print axioms Xinghan.Plane.change_valid
#print axioms Xinghan.Plane.in_pair_swap
#print axioms Xinghan.Plane.same_pair
#print axioms Xinghan.Plane.undo_change
#print axioms Xinghan.Plane.orbit_four
#print axioms Xinghan.Plane.longer_nodes
#print axioms Xinghan.Plane.triangle_free_budget
#print axioms Xinghan.Plane.bipartite_free
#print axioms Xinghan.Plane.exclude_bipartite
#print axioms Xinghan.Plane.undirected_graph
#print axioms Xinghan.Plane.drawing_minor
#print axioms Xinghan.Plane.clique_list
#print axioms Xinghan.Plane.drawing_excludes
#print axioms Xinghan.Plane.drawing_planar
#print axioms Xinghan.Plane.keep_names
#print axioms Xinghan.Plane.palette_iff
#print axioms Xinghan.Plane.names_support
#print axioms Xinghan.Plane.critical_graph
#print axioms Xinghan.Plane.wheel_at
#print axioms Xinghan.Plane.critical_wheel
#print axioms Xinghan.Plane.signs_of_double_use
#print axioms Xinghan.Plane.real_plane_of_double_use
#print axioms Xinghan.Plane.state_from_cut
#print axioms Xinghan.Plane.all_motion
#print axioms Xinghan.Plane.every_critical_clock
#print axioms Xinghan.Plane.wheel_clean
#print axioms Xinghan.Plane.view_clean
#print axioms Xinghan.Plane.sum_view
#print axioms Xinghan.Plane.vacancy_view
#print axioms Xinghan.Plane.twins_view
#print axioms Xinghan.Plane.three_rim
#print axioms Xinghan.Plane.vacancy_twin
#print axioms Xinghan.Plane.twin_first
#print axioms Xinghan.Plane.twin_formula
#print axioms Xinghan.Plane.tally_yes
#print axioms Xinghan.Plane.tally_no
#print axioms Xinghan.Plane.viewed_twice
#print axioms Xinghan.Plane.readings_view
#print axioms Xinghan.Plane.pair_two
#print axioms Xinghan.Plane.two_readings
#print axioms Xinghan.Plane.paired_exit
#print axioms Xinghan.Plane.mate_first
#print axioms Xinghan.Plane.mate_second
#print axioms Xinghan.Plane.mate_cover
#print axioms Xinghan.Plane.flip_complement
#print axioms Xinghan.Plane.exchange_fixed
#print axioms Xinghan.Plane.exchange_both
#print axioms Xinghan.Plane.exchange_across
#print axioms Xinghan.Plane.entry_tone
#print axioms Xinghan.Plane.exchange_retains
#print axioms Xinghan.Plane.exchange_other
#print axioms Xinghan.Plane.switched_good
#print axioms Xinghan.Plane.paired_switch
#print axioms Xinghan.Plane.stable_set
#print axioms Xinghan.Plane.free_forward
#print axioms Xinghan.Plane.free_iff
#print axioms Xinghan.Plane.open_transfer
#print axioms Xinghan.Plane.free_count
#print axioms Xinghan.Plane.categories
#print axioms Xinghan.Plane.reading_exit_split
#print axioms Xinghan.Plane.exits_at_origin
#print axioms Xinghan.Plane.sum_totals
#print axioms Xinghan.Plane.totals_readings
#print axioms Xinghan.Plane.totals_exits
#print axioms Xinghan.Plane.partition_readings
#print axioms Xinghan.Plane.four_exits
#print axioms Xinghan.Plane.quarter_iff
#print axioms Xinghan.Plane.sealed_iff
#print axioms Xinghan.Plane.count_twins
#print axioms Xinghan.Plane.quarter_twins
#print axioms Xinghan.Plane.exit_at
#print axioms Xinghan.Plane.some_exit
#print axioms Xinghan.Plane.equal_odd_if_blocked
#print axioms Xinghan.Plane.whole_stable
#print axioms Xinghan.Plane.solution_counts
#print axioms Xinghan.Plane.projection_suffices
#print axioms Xinghan.Plane.projection_goal_iff
#print axioms Xinghan.Plane.real_plane_of_projections
#print axioms Xinghan.Plane.rotate_six
#print axioms Xinghan.Plane.reflect_six
#print axioms Xinghan.Plane.reflect_mark
#print axioms Xinghan.Plane.no_twin_marks
#print axioms Xinghan.Plane.transfer_mark
#print axioms Xinghan.Plane.transfer_pair
#print axioms Xinghan.Plane.tally_disjoint
#print axioms Xinghan.Plane.opposite_pair
#print axioms Xinghan.Plane.one_edge
#print axioms Xinghan.Plane.reverse_blank
#print axioms Xinghan.Plane.same_error
#print axioms Xinghan.Plane.pass_good
#print axioms Xinghan.Plane.pass_flank
#print axioms Xinghan.Plane.edge_rows
#print axioms Xinghan.Plane.edge_rises
#print axioms Xinghan.Plane.common_weight
#print axioms Xinghan.Plane.weight_order
#print axioms Xinghan.Plane.turn_hex
#print axioms Xinghan.Plane.flank_hex
#print axioms Xinghan.Plane.every_six
#print axioms Xinghan.Plane.six_flow_point
#print axioms Xinghan.Plane.common_hex
#print axioms Xinghan.Plane.six_flow
#print axioms Xinghan.Plane.outer_weights
#print axioms Xinghan.Plane.imbalance_colours
#print axioms Xinghan.Plane.catalogue_support
#print axioms Xinghan.Plane.as_state
#print axioms Xinghan.Plane.filtered_size
#print axioms Xinghan.Plane.catalogue_size
#print axioms Xinghan.Plane.marked_zero
#print axioms Xinghan.Plane.common_pent
#print axioms Xinghan.Plane.uniform_edge
#print axioms Xinghan.Plane.peripheral
#print axioms Xinghan.Plane.centred_wheel
#print axioms Xinghan.Plane.fifth_weight
#print axioms Xinghan.Plane.flip_shared
#print axioms Xinghan.Plane.adjacent_five
#print axioms Xinghan.Plane.coupled_five
#print axioms Xinghan.Plane.sides_apart
#print axioms Xinghan.Plane.six_to_five
#print axioms Xinghan.Plane.four_across
#print axioms Xinghan.Plane.complement_fence
#print axioms Xinghan.Plane.component_touches
#print axioms Xinghan.Plane.paint_far
#print axioms Xinghan.Plane.sew_sides
#print axioms Xinghan.Plane.no_almost_clique
#print axioms Xinghan.Plane.trail_ends
#print axioms Xinghan.Plane.truncate_trail
#print axioms Xinghan.Plane.make_trail
#print axioms Xinghan.Plane.trail_start
#print axioms Xinghan.Plane.trail_reverse
#print axioms Xinghan.Plane.trail_draw
#print axioms Xinghan.Plane.split_last
#print axioms Xinghan.Plane.split_trail
#print axioms Xinghan.Plane.trail_lift
#print axioms Xinghan.Plane.two_gathers
#print axioms Xinghan.Plane.split_five
#print axioms Xinghan.Plane.around_critical
#print axioms Xinghan.Plane.contact_cannot_be_single
#print axioms Xinghan.Plane.two_contacts
#print axioms Xinghan.Plane.lane_end
#print axioms Xinghan.Plane.edge_barrier
#print axioms Xinghan.Plane.cut_iff
#print axioms Xinghan.Plane.full_cut
#print axioms Xinghan.Plane.changed_good
#print axioms Xinghan.Plane.swap_hit
#print axioms Xinghan.Plane.sole_route
#print axioms Xinghan.Plane.free_flanks
#print axioms Xinghan.Plane.change_avoid
#print axioms Xinghan.Plane.change_back
#print axioms Xinghan.Plane.carries_on
#print axioms Xinghan.Plane.edge_off
#print axioms Xinghan.Plane.side_twice
#print axioms Xinghan.Plane.side_values
#print axioms Xinghan.Plane.event_sum
#print axioms Xinghan.Plane.events_closed
#print axioms Xinghan.Plane.three_sides
#print axioms Xinghan.Plane.mem_single
#print axioms Xinghan.Plane.singles_closed
#print axioms Xinghan.Plane.triple_count
#print axioms Xinghan.Plane.frozen_closed
#print axioms Xinghan.Plane.frozen_triple
#print axioms Xinghan.Plane.one_inclusion
#print axioms Xinghan.Plane.inclusion_counts
#print axioms Xinghan.Plane.two_tones
#print axioms Xinghan.Plane.spans_unique
#print axioms Xinghan.Plane.connected_count
#print axioms Xinghan.Plane.area_twice
#print axioms Xinghan.Plane.tint_closed
#print axioms Xinghan.Plane.join_mem
#print axioms Xinghan.Plane.split_count
#print axioms Xinghan.Plane.vanish_three
#print axioms Xinghan.Plane.spanning_count
#print axioms Xinghan.Plane.neighbour_clear
#print axioms Xinghan.Plane.records_iff
#print axioms Xinghan.Plane.outside_family
#print axioms Xinghan.Plane.first_restrictions
#print axioms Xinghan.Plane.outside_triple
#print axioms Xinghan.Plane.must_vanish
#print axioms Xinghan.Plane.signs_of_spanning
#print axioms Xinghan.Plane.real_plane_of_spanning
#print axioms Xinghan.Plane.edge_list_iff
#print axioms Xinghan.Plane.batch_mem
#print axioms Xinghan.Plane.switch_read
#print axioms Xinghan.Plane.equal_by_switch
#print axioms Xinghan.Plane.other_names
#print axioms Xinghan.Plane.divide_site
#print axioms Xinghan.Plane.unlinked_balance
#print axioms Xinghan.Plane.three_lights
#print axioms Xinghan.Plane.remaining_size
#print axioms Xinghan.Plane.path_numbers
#print axioms Xinghan.Plane.signed_routes
#print axioms Xinghan.Plane.link_from_sum
#print axioms Xinghan.Plane.lift_channel
#print axioms Xinghan.Plane.incompatible_paths
#print axioms Xinghan.Plane.repair_fault
#print axioms Xinghan.Plane.repair_from_span
#print axioms Xinghan.Plane.colour_from_span
#print axioms Xinghan.Plane.centre_sheltered
#print axioms Xinghan.Plane.adjacent_sheltered
#print axioms Xinghan.Plane.expand_shelter
#print axioms Xinghan.Plane.in_one_shelter
#print axioms Xinghan.Plane.extra_still
#print axioms Xinghan.Plane.rewalk
#print axioms Xinghan.Plane.two_touch
#print axioms Xinghan.Plane.discard_tests
#print axioms Xinghan.Plane.repair_with_tests
#print axioms Xinghan.Plane.tested_of_spanning
#print axioms Xinghan.Plane.colour_from_tests
#print axioms Xinghan.Plane.signs_of_tests
#print axioms Xinghan.Plane.real_plane_of_tests
#print axioms Xinghan.Plane.adj_tone
#print axioms Xinghan.Plane.keep_off
#print axioms Xinghan.Plane.keep_far
#print axioms Xinghan.Plane.no_two_pairs
#print axioms Xinghan.Plane.left_bins
#print axioms Xinghan.Plane.right_bins
#print axioms Xinghan.Plane.split_bins
#print axioms Xinghan.Plane.square_balance
#print axioms Xinghan.Plane.choose_names
#print axioms Xinghan.Plane.four_cover
#print axioms Xinghan.Plane.unit_row
#print axioms Xinghan.Plane.nine_cells
#print axioms Xinghan.Plane.grid_identity
#print axioms Xinghan.Plane.has_sym
#print axioms Xinghan.Plane.entries_reflect
#print axioms Xinghan.Plane.mute_reflect
#print axioms Xinghan.Plane.end_reflect
#print axioms Xinghan.Plane.silent_switch
#print axioms Xinghan.Plane.switch_equal
#print axioms Xinghan.Plane.switch_different
#print axioms Xinghan.Plane.full_arc
#print axioms Xinghan.Plane.silent_account
#print axioms Xinghan.Plane.entries_le
#print axioms Xinghan.Plane.switch_other_end
#print axioms Xinghan.Plane.silent_lower
#print axioms Xinghan.Plane.silent_upper
#print axioms Xinghan.Plane.limited_silence
#print axioms Xinghan.Plane.reach_budget
#print axioms Xinghan.Plane.ninth_budget
#print axioms Xinghan.Plane.fixed_ninth
#print axioms Xinghan.Plane.fixed_route
#print axioms Xinghan.Plane.slice_ends
#print axioms Xinghan.Plane.all_slices
#print axioms Xinghan.Plane.one_ninth
#print axioms Xinghan.Plane.end_connection
#print axioms Xinghan.Plane.unlock_left
#print axioms Xinghan.Plane.unlock_right
#print axioms Xinghan.Plane.reverse_names
#print axioms Xinghan.Plane.join_sides
#print axioms Xinghan.Plane.off_empty
#print axioms Xinghan.Plane.ten_cells
#print axioms Xinghan.Plane.ten_size
#print axioms Xinghan.Plane.four_link
#print axioms Xinghan.Plane.different_names
#print axioms Xinghan.Plane.no_mixed_first
#print axioms Xinghan.Plane.no_mixed_last
#print axioms Xinghan.Plane.in_reach
#print axioms Xinghan.Plane.reach_locked
#print axioms Xinghan.Plane.force_separate
#print axioms Xinghan.Plane.other_fifth
#print axioms Xinghan.Plane.five_locks
#print axioms Xinghan.Plane.ten_or_zero
#print axioms Xinghan.Plane.three_fifths
#print axioms Xinghan.Plane.crosses_at_wheel
#print axioms Xinghan.Plane.wheel_arc
#print axioms Xinghan.Plane.full_at_wheel
#print axioms Xinghan.Plane.wheel_ends
#print axioms Xinghan.Plane.ninth_wheel
#print axioms Xinghan.Plane.fraction_wheel
#print axioms Xinghan.Plane.MovesAt.extend
#print axioms Xinghan.Plane.MovesAt.valid
#print axioms Xinghan.Plane.MovesAt.swapEnds
#print axioms Xinghan.Plane.noArrival.before
#print axioms Xinghan.Plane.noArrival.same_from_back
#print axioms Xinghan.Plane.arc_reverse
#print axioms Xinghan.Plane.any_alternating
#print axioms Xinghan.Plane.join_start
#print axioms Xinghan.Plane.equal_first
#print axioms Xinghan.Plane.at_inj
#print axioms Xinghan.Plane.sweep_inj
#print axioms Xinghan.Plane.first_pivot
#print axioms Xinghan.Plane.middle_required
#print axioms Xinghan.Plane.first_sweep
#print axioms Xinghan.Plane.equal_palette
#print axioms Xinghan.Plane.trace_spread
#print axioms Xinghan.Plane.spread_distinct
#print axioms Xinghan.Plane.three_moves
#print axioms Xinghan.Plane.at_level
#print axioms Xinghan.Plane.level_grows
#print axioms Xinghan.Plane.few_sites
#print axioms Xinghan.Plane.level_double
#print axioms Xinghan.Plane.level_exponential
#print axioms Xinghan.Plane.bound_moves
#print axioms Xinghan.Plane.short_connection
#print axioms Xinghan.Plane.bounded_wheel
#print axioms Xinghan.Plane.wheel_exception
#print axioms Xinghan.Plane.signs_of_fractions
#print axioms Xinghan.Plane.real_plane_of_fractions
#print axioms Xinghan.Plane.hop_from
#print axioms Xinghan.Plane.hop_to
#print axioms Xinghan.Plane.hop_start
#print axioms Xinghan.Plane.hop_end
#print axioms Xinghan.Plane.no_past_eq
#print axioms Xinghan.Plane.no_next_eq
#print axioms Xinghan.Plane.turn_out
#print axioms Xinghan.Plane.turn_one
#print axioms Xinghan.Plane.turn_inj
#print axioms Xinghan.Plane.turn_visits
#print axioms Xinghan.Plane.glow_pair
#print axioms Xinghan.Plane.glow_ne
#print axioms Xinghan.Plane.glow_inj
#print axioms Xinghan.Plane.turn_pair
#print axioms Xinghan.Plane.turn_same
#print axioms Xinghan.Plane.pulse_square
#print axioms Xinghan.Plane.transported_even
#print axioms Xinghan.Plane.self_even
#print axioms Xinghan.Plane.pulse_diff
#print axioms Xinghan.Plane.pulse_step
#print axioms Xinghan.Plane.band_right
#print axioms Xinghan.Plane.wrap_le
#print axioms Xinghan.Plane.outside_link
#print axioms Xinghan.Plane.inner_whole
#print axioms Xinghan.Plane.outer_whole
#print axioms Xinghan.Plane.transport_pulse
#print axioms Xinghan.Plane.transfer_flags
#print axioms Xinghan.Plane.along_hops
#print axioms Xinghan.Plane.flags_suffice
#print axioms Xinghan.Plane.self_resonates
#print axioms Xinghan.Plane.nested_hop
#print axioms Xinghan.Plane.first_difference
#print axioms Xinghan.Plane.recover_hops
#print axioms Xinghan.Plane.recover_disk
#print axioms Xinghan.Plane.mark_transport
#print axioms Xinghan.Plane.forward_visit
#print axioms Xinghan.Plane.arcBill_le
#print axioms Xinghan.Plane.mark_domination
#print axioms Xinghan.Plane.rank_jump
#print axioms Xinghan.Plane.rank_back
#print axioms Xinghan.Plane.score_rigid
#print axioms Xinghan.Plane.cut_mono
#print axioms Xinghan.Plane.cut_zero
#print axioms Xinghan.Plane.cut_inherited
#print axioms Xinghan.Plane.consecutive_band
#print axioms Xinghan.Plane.end_of_first
#print axioms Xinghan.Plane.next_exists
#print axioms Xinghan.Plane.band_connection
#print axioms Xinghan.Plane.sign_cases
#print axioms Xinghan.Plane.bit_iff
#print axioms Xinghan.Plane.lift_whole
#print axioms Xinghan.Plane.lift_here
#print axioms Xinghan.Plane.unflipInk
#print axioms Xinghan.Plane.read_flip
#print axioms Xinghan.Plane.read_exists
#print axioms Xinghan.Plane.moment_even
#print axioms Xinghan.Plane.moment_forces
#print axioms Xinghan.Plane.same_ink
#print axioms Xinghan.Plane.flat_flip
#print axioms Xinghan.Plane.shift_twice
#print axioms Xinghan.Plane.flat_shift
#print axioms Xinghan.Plane.flat_equal
#print axioms Xinghan.Plane.band_formula
#print axioms Xinghan.Plane.disk_formula
#print axioms Xinghan.Plane.symmetric_parts
#print axioms Xinghan.Plane.via_iff
#print axioms Xinghan.Plane.indicator_expansion
#print axioms Xinghan.Plane.equal_flat
#print axioms Xinghan.Plane.weighted_inclusion
#print axioms Xinghan.Plane.group_edge_terms
#print axioms Xinghan.Plane.fixed_expansion
#print axioms Xinghan.Plane.moment_expansion
#print axioms Xinghan.Plane.coefficient_exists
#print axioms Xinghan.Plane.disk_member
#print axioms Xinghan.Plane.leading_exists
#print axioms Xinghan.Plane.highest_moment
#print axioms Xinghan.Plane.visible_disk
#print axioms Xinghan.Plane.edge_same
#print axioms Xinghan.Plane.chain_value
#print axioms Xinghan.Plane.chain_flip
#print axioms Xinghan.Plane.rows_flip
#print axioms Xinghan.Plane.same_slice
#print axioms Xinghan.Plane.binds_disk
#print axioms Xinghan.Plane.bound_slice
#print axioms Xinghan.Plane.linked_slice
#print axioms Xinghan.Plane.disk_chain
#print axioms Xinghan.Plane.moment_when_bound
#print axioms Xinghan.Plane.moment_on_linked
#print axioms Xinghan.Plane.moment_bound
#print axioms Xinghan.Plane.disk_lower_bound
#print axioms Xinghan.Plane.edge_walk
#print axioms Xinghan.Plane.arc_flat
#print axioms Xinghan.Plane.pair_link
#print axioms Xinghan.Plane.via_all
#print axioms Xinghan.Plane.rim_disk
#print axioms Xinghan.Plane.rim_rows
#print axioms Xinghan.Plane.rim_connection
#print axioms Xinghan.Plane.prior_turn
#print axioms Xinghan.Plane.prior_shuts
#print axioms Xinghan.Plane.sees_ne
#print axioms Xinghan.Plane.sees_trans
#print axioms Xinghan.Plane.free_incoming
#print axioms Xinghan.Plane.height_parts
#print axioms Xinghan.Plane.toggle_back
#print axioms Xinghan.Plane.toggle_else
#print axioms Xinghan.Plane.toggle_far
#print axioms Xinghan.Plane.toggle_self
#print axioms Xinghan.Plane.local_far
#print axioms Xinghan.Plane.local_total
#print axioms Xinghan.Plane.peel_bit
#print axioms Xinghan.Plane.peel_all
#print axioms Xinghan.Plane.spread_fixed
#print axioms Xinghan.Plane.trim_only
#print axioms Xinghan.Plane.trim_spread
#print axioms Xinghan.Plane.spread_trim
#print axioms Xinghan.Plane.turn_sum
#print axioms Xinghan.Plane.flag_range
#print axioms Xinghan.Plane.height_adjacent
#print axioms Xinghan.Plane.before_start
#print axioms Xinghan.Plane.previous_place
#print axioms Xinghan.Plane.strict_height
#print axioms Xinghan.Plane.incoming_grid
#print axioms Xinghan.Plane.outgoing_grid
#print axioms Xinghan.Plane.marks_exist
#print axioms Xinghan.Plane.transported_grid
#print axioms Xinghan.Plane.grid_survives
#print axioms Xinghan.Plane.one_outgoing
#print axioms Xinghan.Plane.mark_basis
#print axioms Xinghan.Plane.band_total
#print axioms Xinghan.Plane.count_by_marks
#print axioms Xinghan.Plane.prefix_empty
#print axioms Xinghan.Plane.prefix_white
#print axioms Xinghan.Plane.grid_connection
#print axioms Xinghan.Plane.kernel_expand
#print axioms Xinghan.Plane.kernel_total
#print axioms Xinghan.Plane.kernel_linked
#print axioms Xinghan.Plane.opposite_twice
#print axioms Xinghan.Plane.opposite_ok
#print axioms Xinghan.Plane.opposite_edges
#print axioms Xinghan.Plane.other_link
#print axioms Xinghan.Plane.both_linked
#print axioms Xinghan.Plane.kernel_bound
#print axioms Xinghan.Plane.last_put
#print axioms Xinghan.Plane.before_put
#print axioms Xinghan.Plane.last_split
#print axioms Xinghan.Plane.sum_last_term
#print axioms Xinghan.Plane.prod_last_term
#print axioms Xinghan.Plane.height_old
#print axioms Xinghan.Plane.height_new
#print axioms Xinghan.Plane.height_update
#print axioms Xinghan.Plane.weight_update
#print axioms Xinghan.Plane.sum_last_bit
#print axioms Xinghan.Plane.layer_step
#print axioms Xinghan.Plane.layer_split
#print axioms Xinghan.Plane.level_recurrence
#print axioms Xinghan.Plane.start_layer
#print axioms Xinghan.Plane.negative_layer
#print axioms Xinghan.Plane.mass_formula
#print axioms Xinghan.Plane.read_range
#print axioms Xinghan.Plane.other_range
#print axioms Xinghan.Plane.one_term_bound
#print axioms Xinghan.Plane.kernel_factorial
#print axioms Xinghan.Plane.factorial_fraction
#print axioms Xinghan.Plane.third_allowed
#print axioms Xinghan.Plane.bias_switch
#print axioms Xinghan.Plane.same_shaded
#print axioms Xinghan.Plane.bias_parts
#print axioms Xinghan.Plane.third_rows_iff
#print axioms Xinghan.Plane.third_signal_routes
#print axioms Xinghan.Plane.third_path
#print axioms Xinghan.Plane.read_mask
#print axioms Xinghan.Plane.mask_turn
#print axioms Xinghan.Plane.turn_joined
#print axioms Xinghan.Plane.walk_to_edges
#print axioms Xinghan.Plane.single_mask
#print axioms Xinghan.Plane.marked_inclusion
#print axioms Xinghan.Plane.direct_valid
#print axioms Xinghan.Plane.direct_inj
#print axioms Xinghan.Plane.lift_choice
#print axioms Xinghan.Plane.listed_mem
#print axioms Xinghan.Plane.product_of_lists
#print axioms Xinghan.Plane.list_iff
#print axioms Xinghan.Plane.masked_product
#print axioms Xinghan.Plane.third_identity
#print axioms Xinghan.Plane.coefficient_path
#print axioms Xinghan.Plane.clear_is_remnant
#print axioms Xinghan.Plane.clear_link
#print axioms Xinghan.Plane.patch_with_mask
#print axioms Xinghan.Plane.repair_from_coefficient
#print axioms Xinghan.Plane.pair_agree
#print axioms Xinghan.Plane.force_along
#print axioms Xinghan.Plane.uniform_bias
#print axioms Xinghan.Plane.read_full_part
#print axioms Xinghan.Plane.all_masks_iff
#print axioms Xinghan.Plane.zone_blue
#print axioms Xinghan.Plane.third_refine
#print axioms Xinghan.Plane.split_coefficient
#print axioms Xinghan.Plane.mask_lift
#print axioms Xinghan.Plane.full_of_masks
#print axioms Xinghan.Plane.detects_colour
#print axioms Xinghan.Plane.signs_of_parts
#print axioms Xinghan.Plane.real_plane_of_parts
#print axioms Xinghan.Plane.real_plane_of_masks
#print axioms Xinghan.Plane.cut_gap
#print axioms Xinghan.Plane.restore_edges
#print axioms Xinghan.Plane.full_of_tests
#print axioms Xinghan.Plane.full_of_spanning
#print axioms Xinghan.Plane.outside_trail
#print axioms Xinghan.Plane.no_third_contact
#print axioms Xinghan.Plane.contact_bound
#print axioms Xinghan.Plane.across_count
#print axioms Xinghan.Plane.friends_subset
#print axioms Xinghan.Plane.swap_common
#print axioms Xinghan.Plane.degree_sub
#print axioms Xinghan.Plane.half_neighbours
#print axioms Xinghan.Plane.high_charge
#print axioms Xinghan.Plane.high_total
#print axioms Xinghan.Plane.twelve_quiet
#print axioms Xinghan.Plane.three_medium
#print axioms Xinghan.Plane.light_edge
#print axioms Xinghan.Plane.light_centres
#print axioms Xinghan.Plane.light_corners
#print axioms Xinghan.Plane.bit_pair
#print axioms Xinghan.Plane.shift_test
#print axioms Xinghan.Plane.zero_test
#print axioms Xinghan.Plane.sector_size
#print axioms Xinghan.Plane.blocks_of_row
#print axioms Xinghan.Plane.shift_blocks
#print axioms Xinghan.Plane.lift_switch
#print axioms Xinghan.Plane.equal_signal
#print axioms Xinghan.Plane.union_rows
#print axioms Xinghan.Plane.test_formula
#print axioms Xinghan.Plane.linear_pair
#print axioms Xinghan.Plane.lift_pair_le
#print axioms Xinghan.Plane.test_count
#print axioms Xinghan.Plane.test_nonnegative
#print axioms Xinghan.Plane.zero_test_iff
#print axioms Xinghan.Plane.test_triangle
#print axioms Xinghan.Plane.linear_total
#print axioms Xinghan.Plane.member_bit
#print axioms Xinghan.Plane.visible_single
#print axioms Xinghan.Plane.sites_linear
#print axioms Xinghan.Plane.rows_swap
#print axioms Xinghan.Plane.colour_pair
#print axioms Xinghan.Plane.coloured_four
#print axioms Xinghan.Plane.even_first
#print axioms Xinghan.Plane.column_clash
#print axioms Xinghan.Plane.steady_mem
#print axioms Xinghan.Plane.join_twin
#print axioms Xinghan.Plane.diagonal_zero
#print axioms Xinghan.Plane.diagonal_pins
#print axioms Xinghan.Plane.diagonal_positive
#print axioms Xinghan.Plane.colour_of_diagonal
#print axioms Xinghan.Plane.join_equal
#print axioms Xinghan.Plane.joined_smaller
#print axioms Xinghan.Plane.joined_supplies
#print axioms Xinghan.Plane.residual_fixed
#print axioms Xinghan.Plane.residual_edge
#print axioms Xinghan.Plane.residual_only
#print axioms Xinghan.Plane.two_joins_colour
#print axioms Xinghan.Plane.exterior_triangle
#print axioms Xinghan.Plane.replace_first
#print axioms Xinghan.Plane.spare_of_three
#print axioms Xinghan.Plane.restore_sides
#print axioms Xinghan.Plane.forced_pair
#print axioms Xinghan.Plane.last_slots
#print axioms Xinghan.Plane.far_slots
#print axioms Xinghan.Plane.choose_twins
#print axioms Xinghan.Plane.twelve_twins
#print axioms Xinghan.Plane.pair_zero
#print axioms Xinghan.Plane.outer_iff
#print axioms Xinghan.Plane.signal_colour
#print axioms Xinghan.Plane.odd_side
#print axioms Xinghan.Plane.four_pull
#print axioms Xinghan.Plane.collision_failure
#print axioms Xinghan.Plane.bit_cancel
#print axioms Xinghan.Plane.test_both_iff
#print axioms Xinghan.Plane.meet_zero
#print axioms Xinghan.Plane.always_nonneg
#print axioms Xinghan.Plane.three_zero
#print axioms Xinghan.Plane.three_positive
#print axioms Xinghan.Plane.fill_three
#print axioms Xinghan.Plane.count_joins
#print axioms Xinghan.Plane.outside_pos
#print axioms Xinghan.Plane.many_tests
#print axioms Xinghan.Plane.signs_of_side_tests
#print axioms Xinghan.Plane.real_plane_of_side_tests
#print axioms Xinghan.Plane.palette_bound
#print axioms Xinghan.Plane.fit_exterior
#print axioms Xinghan.Plane.centre_options
#print axioms Xinghan.Plane.fits_mismatch
#print axioms Xinghan.Plane.replace_both
#print axioms Xinghan.Plane.extend_mismatch
#print axioms Xinghan.Plane.fits_iff_three
#print axioms Xinghan.Plane.Spin.x_eval
#print axioms Xinghan.Plane.Spin.y_eval
#print axioms Xinghan.Plane.Spin.q_eval
#print axioms Xinghan.Plane.Spin.compose
#print axioms Xinghan.Plane.Spin.next_odd
#print axioms Xinghan.Plane.Spin.prev_odd
#print axioms Xinghan.Plane.Spin.left_zero
#print axioms Xinghan.Plane.Spin.invert_twice
#print axioms Xinghan.Plane.Spin.lane_invert
#print axioms Xinghan.Plane.Spin.op_ext
#print axioms Xinghan.Plane.Spin.sub_eval
#print axioms Xinghan.Plane.Spin.neg_eval
#print axioms Xinghan.Plane.Spin.pass_X
#print axioms Xinghan.Plane.Spin.pass_Y
#print axioms Xinghan.Plane.Spin.pass
#print axioms Xinghan.Plane.Spin.tile_pass
#print axioms Xinghan.Plane.Spin.line_cons
#print axioms Xinghan.Plane.Spin.twist_right
#print axioms Xinghan.Plane.Spin.twist_left
#print axioms Xinghan.Plane.Spin.line_congr
#print axioms Xinghan.Plane.Spin.initial_change
#print axioms Xinghan.Plane.Spin.later_change
#print axioms Xinghan.Plane.Spin.telescope
#print axioms Xinghan.Plane.Spin.inverse_until
#print axioms Xinghan.Plane.Spin.move_stays
#print axioms Xinghan.Plane.Spin.moves_here
#print axioms Xinghan.Plane.Spin.moves_lane
#print axioms Xinghan.Plane.Spin.flip_total
#print axioms Xinghan.Plane.Spin.bridge_blocks
#print axioms Xinghan.Plane.Spin.turn_sum_eq
#print axioms Xinghan.Plane.Spin.slide_sum
#print axioms Xinghan.Plane.Spin.tag_cast
#print axioms Xinghan.Plane.Spin.entry_injective
#print axioms Xinghan.Plane.Spin.unit_value
#print axioms Xinghan.Plane.Spin.value_int
#print axioms Xinghan.Plane.Spin.divide_column
#print axioms Xinghan.Plane.Spin.off_diag
#print axioms Xinghan.Plane.Spin.diag
#print axioms Xinghan.Plane.Spin.minus_fixed
#print axioms Xinghan.Plane.Spin.line_fixed
#print axioms Xinghan.Plane.Spin.add_eval
#print axioms Xinghan.Plane.Spin.sum_eval
#print axioms Xinghan.Plane.Spin.base_value
#print axioms Xinghan.Plane.Spin.at_zero
#print axioms Xinghan.Plane.Spin.by_lane
#print axioms Xinghan.Plane.Spin.commutes
#print axioms Xinghan.Plane.Spin.sum_weight
#print axioms Xinghan.Plane.Spin.inactive
#print axioms Xinghan.Plane.Spin.line_split
#print axioms Xinghan.Plane.Spin.start_zero
#print axioms Xinghan.Plane.Spin.front_batch
#print axioms Xinghan.Plane.Spin.read_tail
#print axioms Xinghan.Plane.Spin.lost_before
#print axioms Xinghan.Plane.Spin.missing_link
#print axioms Xinghan.Plane.Spin.only_linked
#print axioms Xinghan.Plane.Spin.plane_pair
#print axioms Xinghan.Plane.Spin.exchange_pair
#print axioms Xinghan.Plane.Spin.single_link
#print axioms Xinghan.Plane.Spin.single_switch_eq
#print axioms Xinghan.Plane.Spin.lane_unchanged
#print axioms Xinghan.Plane.Spin.any_union
#print axioms Xinghan.Plane.Spin.orbit_flexible
#print axioms Xinghan.Plane.Spin.keeps_proper
#print axioms Xinghan.Plane.Spin.linked_in
#print axioms Xinghan.Plane.Spin.from_given
#print axioms Xinghan.Plane.Spin.pent_of_full
#print axioms Xinghan.Plane.Spin.step_val
#print axioms Xinghan.Plane.Spin.short_rim
#print axioms Xinghan.Plane.Spin.long_rim
#print axioms Xinghan.Plane.Spin.proper_diff
#print axioms Xinghan.Plane.Spin.dark_end
#print axioms Xinghan.Plane.Spin.no_cross
#print axioms Xinghan.Plane.Spin.light_behind
#print axioms Xinghan.Plane.Spin.light_pair
#print axioms Xinghan.Plane.Spin.sorted_three
#print axioms Xinghan.Plane.Spin.sorted_four
#print axioms Xinghan.Plane.Spin.tile_live
#print axioms Xinghan.Plane.Spin.short_weight
#print axioms Xinghan.Plane.Spin.long_weight
#print axioms Xinghan.Plane.Spin.black_front
#print axioms Xinghan.Plane.Spin.black_back
#print axioms Xinghan.Plane.Spin.light_mid
#print axioms Xinghan.Plane.Spin.dark_mid
#print axioms Xinghan.Plane.Spin.flip_shade
#print axioms Xinghan.Plane.Spin.sq_shade
#print axioms Xinghan.Plane.Spin.shade_product
#print axioms Xinghan.Plane.Spin.long_cost
#print axioms Xinghan.Plane.Spin.short_same
#print axioms Xinghan.Plane.Spin.short_diff
#print axioms Xinghan.Plane.Spin.three_bits
#print axioms Xinghan.Plane.Spin.spare_bit
#print axioms Xinghan.Plane.Spin.short_cost
#print axioms Xinghan.Plane.Spin.dark_only
#print axioms Xinghan.Plane.Spin.tariff
#print axioms Xinghan.Plane.Spin.two_costs
#print axioms Xinghan.Plane.Spin.ratio_numbers
#print axioms Xinghan.Plane.Spin.sealed_ratio
#print axioms Xinghan.Plane.Spin.exit_of_imbalance
#print axioms Xinghan.Plane.Spin.shear_keep
#print axioms Xinghan.Plane.Spin.shear_inv
#print axioms Xinghan.Plane.Spin.shear_rows
#print axioms Xinghan.Plane.Spin.shear_sum
#print axioms Xinghan.Plane.Spin.three_axes
#print axioms Xinghan.Plane.Spin.three_equal
#print axioms Xinghan.Plane.Spin.down_eq
#print axioms Xinghan.Plane.Spin.c_half
#print axioms Xinghan.Plane.Spin.halve
#print axioms Xinghan.Plane.Spin.changeA_first
#print axioms Xinghan.Plane.Spin.changeA_twice
#print axioms Xinghan.Plane.Spin.changeA_member
#print axioms Xinghan.Plane.Spin.changeA_line
#print axioms Xinghan.Plane.Spin.sum_pick
#print axioms Xinghan.Plane.Spin.path_split
#print axioms Xinghan.Plane.Spin.pair_identity
#print axioms Xinghan.Plane.Spin.short_light
#print axioms Xinghan.Plane.Spin.short_exact
#print axioms Xinghan.Plane.Spin.extra_cost
#print axioms Xinghan.Plane.Spin.extra_eq
#print axioms Xinghan.Plane.Spin.wheel_pent
#print axioms Xinghan.Plane.Spin.diag_coinc
#print axioms Xinghan.Plane.Spin.diag_extra
#print axioms Xinghan.Plane.Spin.diag_signed
#print axioms Xinghan.Plane.Spin.no_vacancy_of_zero
#print axioms Xinghan.Plane.Spin.all_five
#print axioms Xinghan.Plane.Spin.every_cut
#print axioms Xinghan.Plane.Spin.wheel_ratio
#print axioms Xinghan.Plane.Spin.quarter_by_paths
#print axioms Xinghan.Plane.Spin.one_cut
#print axioms Xinghan.Plane.Spin.every_flex
#print axioms Xinghan.Plane.Spin.gap_iff
#print axioms Xinghan.Plane.Spin.gap_goal_iff
#print axioms Xinghan.Plane.Spin.real_plane_of_gap
#print axioms Xinghan.Plane.Canopy.ext_field
#print axioms Xinghan.Plane.Canopy.extract
#print axioms Xinghan.Plane.Canopy.eta_put
#print axioms Xinghan.Plane.Canopy.alive_iff
#print axioms Xinghan.Plane.Canopy.undo_gap
#print axioms Xinghan.Plane.Canopy.gap_undo
#print axioms Xinghan.Plane.Canopy.fringe_add
#print axioms Xinghan.Plane.Canopy.cross_add
#print axioms Xinghan.Plane.Canopy.gap_add
#print axioms Xinghan.Plane.Canopy.tape_length
#print axioms Xinghan.Plane.Canopy.cut_tape
#print axioms Xinghan.Plane.Canopy.tape_inj
#print axioms Xinghan.Plane.Canopy.tape_onto
#print axioms Xinghan.Plane.Canopy.reorder_eq
#print axioms Xinghan.Plane.Canopy.tape_add
#print axioms Xinghan.Plane.Canopy.transport_iff
#print axioms Xinghan.Plane.Canopy.transport_comp
#print axioms Xinghan.Plane.Canopy.plot_joint
#print axioms Xinghan.Plane.Canopy.plot_inj
#print axioms Xinghan.Plane.Canopy.third_zero
#print axioms Xinghan.Plane.Canopy.sum_steps
#print axioms Xinghan.Plane.Canopy.steps_fork
#print axioms Xinghan.Plane.Canopy.pivot_shift
#print axioms Xinghan.Plane.Canopy.labels_eq
#print axioms Xinghan.Plane.Canopy.word_eq_iff
#print axioms Xinghan.Plane.Canopy.shared_iff
#print axioms Xinghan.Plane.Canopy.run_rule
#print axioms Xinghan.Plane.Canopy.gate_distinct
#print axioms Xinghan.Plane.Canopy.run_labels
#print axioms Xinghan.Plane.Canopy.run_iff
#print axioms Xinghan.Plane.Canopy.parses_run
#print axioms Xinghan.Plane.Canopy.vec_assoc
#print axioms Xinghan.Plane.Canopy.xor_swap
#print axioms Xinghan.Plane.Canopy.cocycle
#print axioms Xinghan.Plane.Canopy.xor_rearrange
#print axioms Xinghan.Plane.Canopy.times_assoc
#print axioms Xinghan.Plane.Canopy.one_times
#print axioms Xinghan.Plane.Canopy.times_one
#print axioms Xinghan.Plane.Canopy.axis_inj
#print axioms Xinghan.Plane.Canopy.quaternion_gate
#print axioms Xinghan.Plane.Canopy.product_append
#print axioms Xinghan.Plane.Canopy.product_labels
#print axioms Xinghan.Plane.Canopy.rigid
#print axioms Xinghan.Plane.Canopy.captured
#print axioms Xinghan.Plane.Canopy.sign_sum
#print axioms Xinghan.Plane.Canopy.opposite
#print axioms Xinghan.Plane.Canopy.two_nonzero
#print axioms Xinghan.Plane.Canopy.jam
#print axioms Xinghan.Plane.Canopy.thrice
#print axioms Xinghan.Plane.Canopy.compressed
#print axioms Xinghan.Plane.Canopy.crossed_rows
#print axioms Xinghan.Plane.Canopy.differences6
#print axioms Xinghan.Plane.Canopy.first_five
#print axioms Xinghan.Plane.Canopy.second_five
#print axioms Xinghan.Plane.Canopy.crossed_impossible
#print axioms Xinghan.Plane.Canopy.ordered_works
#print axioms Xinghan.Plane.Canopy.strip_ne
#print axioms Xinghan.Plane.Canopy.strip_len
#print axioms Xinghan.Plane.Canopy.decode_diff
#print axioms Xinghan.Plane.Canopy.arrive
#print axioms Xinghan.Plane.Canopy.diff_triangle
#print axioms Xinghan.Plane.Canopy.record_join
#print axioms Xinghan.Plane.Canopy.strip_run
#print axioms Xinghan.Plane.Canopy.strip_shared
#print axioms Xinghan.Plane.Canopy.step_sum
#print axioms Xinghan.Plane.Canopy.run_strip
#print axioms Xinghan.Plane.Canopy.follow
#print axioms Xinghan.Plane.Canopy.curve_inj
#print axioms Xinghan.Plane.Canopy.shared_strip
#print axioms Xinghan.Plane.Canopy.fan_deg
#print axioms Xinghan.Plane.Canopy.walk_join
#print axioms Xinghan.Plane.Canopy.walk_strip
#print axioms Xinghan.Plane.Canopy.right_strip
#print axioms Xinghan.Plane.Canopy.left_strip
#print axioms Xinghan.Plane.Canopy.avoiding
#print axioms Xinghan.Plane.Canopy.each_fan
#print axioms Xinghan.Plane.Canopy.guard_flip
#print axioms Xinghan.Plane.Canopy.two_spares
#print axioms Xinghan.Plane.Canopy.shift_left
#print axioms Xinghan.Plane.Canopy.shift_right
#print axioms Xinghan.Plane.Canopy.extend_right
#print axioms Xinghan.Plane.Canopy.extend_left
#print axioms Xinghan.Plane.Canopy.at_split
#print axioms Xinghan.Plane.Canopy.schedule
#print axioms Xinghan.Plane.Canopy.fan_pair
#print axioms Xinghan.Plane.Canopy.two_fans
#print axioms Xinghan.Plane.Canopy.two_fans_deg
#print axioms Xinghan.Plane.Canopy.nonzero_fans
#print axioms Xinghan.Plane.Canopy.secure_shared
#print axioms Xinghan.Plane.Canopy.secure_equal
#print axioms Xinghan.Plane.Canopy.secure_symm
#print axioms Xinghan.Plane.Canopy.walk_entry
#print axioms Xinghan.Plane.Canopy.walk_exit
#print axioms Xinghan.Plane.Canopy.secure_fans
#print axioms Xinghan.Plane.Canopy.secure_leaf
#print axioms Xinghan.Plane.Canopy.secure_fork
#print axioms Xinghan.Plane.Canopy.enters_side
#print axioms Xinghan.Plane.Canopy.leaves_side
#print axioms Xinghan.Plane.Canopy.prepend
#print axioms Xinghan.Plane.Canopy.postpend
#print axioms Xinghan.Plane.Canopy.grow_left
#print axioms Xinghan.Plane.Canopy.grow_right
#print axioms Xinghan.Plane.Canopy.turn_room
#print axioms Xinghan.Plane.Canopy.secure_turn
#print axioms Xinghan.Plane.Canopy.rules_sound
#print axioms Xinghan.Plane.Canopy.rules_nonzero
#print axioms Xinghan.Plane.Canopy.tree_iff_ternary
#print axioms Xinghan.Plane.Canopy.bits_suffice
#print axioms Xinghan.Plane.Canopy.positions
#print axioms Xinghan.Plane.Canopy.draw
#print axioms Xinghan.Plane.Canopy.split_strip
#print axioms Xinghan.Plane.Canopy.respects_join
#print axioms Xinghan.Plane.Canopy.check_layout
#print axioms Xinghan.Plane.Canopy.stays_rev
#print axioms Xinghan.Plane.Canopy.fee_rev
#print axioms Xinghan.Plane.Canopy.zero_triangle
#print axioms Xinghan.Plane.Canopy.complete_join
#print axioms Xinghan.Plane.Canopy.complete_split
#print axioms Xinghan.Plane.Canopy.root_edge
#print axioms Xinghan.Plane.Canopy.flux_join
#print axioms Xinghan.Plane.Canopy.flux_layout
#print axioms Xinghan.Plane.Canopy.ordered_split
#print axioms Xinghan.Plane.Canopy.all_inside
#print axioms Xinghan.Plane.Canopy.no_cross
#print axioms Xinghan.Plane.Canopy.places_sorted
#print axioms Xinghan.Plane.Canopy.layout_frame
#print axioms Xinghan.Plane.Canopy.flat_zero
#print axioms Xinghan.Plane.Canopy.flat_arc
#print axioms Xinghan.Plane.Canopy.link_self
#print axioms Xinghan.Plane.Canopy.link_reverse
#print axioms Xinghan.Plane.Canopy.link_add
#print axioms Xinghan.Plane.Canopy.dark_arc
#print axioms Xinghan.Plane.Canopy.dark_move
#print axioms Xinghan.Plane.Canopy.light_move
#print axioms Xinghan.Plane.Canopy.one_corner
#print axioms Xinghan.Plane.Canopy.at_four
#print axioms Xinghan.Plane.Canopy.at_inner
#print axioms Xinghan.Plane.Canopy.signs_low
#print axioms Xinghan.Plane.Canopy.twin_layout
#print axioms Xinghan.Plane.Canopy.over_over
#print axioms Xinghan.Plane.Canopy.signs_toggle
#print axioms Xinghan.Plane.Canopy.page_switch
#print axioms Xinghan.Plane.Canopy.fixed_switch
#print axioms Xinghan.Plane.Canopy.stripe
#print axioms Xinghan.Plane.Canopy.stripe_law
#print axioms Xinghan.Plane.Canopy.weighted_law
#print axioms Xinghan.Plane.Canopy.totals_law
#print axioms Xinghan.Plane.Canopy.shade_new
#print axioms Xinghan.Plane.Canopy.shade_old
#print axioms Xinghan.Plane.Canopy.four_labels
#print axioms Xinghan.Plane.Canopy.strip_perm
#print axioms Xinghan.Plane.Canopy.move_meet
#print axioms Xinghan.Plane.Canopy.meet_same
#print axioms Xinghan.Plane.Canopy.exchange_meet
#print axioms Xinghan.Plane.Canopy.ribbon_all
#print axioms Xinghan.Plane.Canopy.positive_iff
#print axioms Xinghan.Plane.Canopy.under_total
#print axioms Xinghan.Plane.Canopy.totals_iff
#print axioms Xinghan.Plane.Canopy.apart_rev
#print axioms Xinghan.Plane.Canopy.bar_zero
#print axioms Xinghan.Plane.Canopy.bar_one
#print axioms Xinghan.Plane.Canopy.bar_symm
#print axioms Xinghan.Plane.Canopy.same_apart
#print axioms Xinghan.Plane.Canopy.tabulate
#print axioms Xinghan.Plane.Canopy.add_ends
#print axioms Xinghan.Plane.Canopy.cast_off_left
#print axioms Xinghan.Plane.Canopy.cast_off_right
#print axioms Xinghan.Plane.Canopy.around_deg
#print axioms Xinghan.Plane.Canopy.around_strip
#print axioms Xinghan.Plane.Canopy.last_entry
#print axioms Xinghan.Plane.Canopy.together
#print axioms Xinghan.Plane.Canopy.same_ends
#print axioms Xinghan.Plane.Canopy.same_first
#print axioms Xinghan.Plane.Canopy.same_last
#print axioms Xinghan.Plane.Canopy.project_zero
#print axioms Xinghan.Plane.Canopy.project_one
#print axioms Xinghan.Plane.Canopy.row_exit
#print axioms Xinghan.Plane.Canopy.col_exit
#print axioms Xinghan.Plane.Canopy.unique_miss
#print axioms Xinghan.Plane.Canopy.make_bits
#print axioms Xinghan.Plane.Canopy.tracks_caps
#print axioms Xinghan.Plane.Canopy.projects_caps
#print axioms Xinghan.Plane.Canopy.two_more
#print axioms Xinghan.Plane.Canopy.tree_iff_bits
#print axioms Xinghan.Plane.Canopy.pair_iff
#print axioms Xinghan.Plane.Canopy.append_steps
#print axioms Xinghan.Plane.Canopy.steps_valid
#print axioms Xinghan.Plane.Canopy.zero_start
#print axioms Xinghan.Plane.Canopy.zero_end
#print axioms Xinghan.Plane.Canopy.fee_balance
#print axioms Xinghan.Plane.Canopy.marks_conflict
#print axioms Xinghan.Plane.Canopy.two_paints
#print axioms Xinghan.Plane.Canopy.check_bits
#print axioms Xinghan.Plane.Canopy.no_opposite
#print axioms Xinghan.Plane.Canopy.census_opposite
#print axioms Xinghan.Plane.Canopy.one_strand
#print axioms Xinghan.Plane.Canopy.strand_square
#print axioms Xinghan.Plane.Canopy.supported_by_neighbor
#print axioms Xinghan.Plane.Canopy.closed_off
#print axioms Xinghan.Plane.Canopy.halve
#print axioms Xinghan.Plane.Canopy.closed_power
#print axioms Xinghan.Plane.Canopy.over_sheet
#print axioms Xinghan.Plane.Canopy.triple_bits
#print axioms Xinghan.Plane.Canopy.triple_twin
#print axioms Xinghan.Plane.Canopy.cell_power
#print axioms Xinghan.Plane.Canopy.print_length
#print axioms Xinghan.Plane.Canopy.print_sum
#print axioms Xinghan.Plane.Canopy.drop_head
#print axioms Xinghan.Plane.Canopy.first_high
#print axioms Xinghan.Plane.Canopy.head_fork
#print axioms Xinghan.Plane.Canopy.print_prefix
#print axioms Xinghan.Plane.Canopy.card_run
#print axioms Xinghan.Plane.Canopy.at_leaf
#print axioms Xinghan.Plane.Canopy.extract_run
#print axioms Xinghan.Plane.Canopy.two_projections
#print axioms Xinghan.Plane.Canopy.paired_len
#print axioms Xinghan.Plane.Canopy.paired_unique
#print axioms Xinghan.Plane.Canopy.window
#print axioms Xinghan.Plane.Canopy.excludes
#print axioms Xinghan.Plane.Canopy.drop_avoids
#print axioms Xinghan.Plane.Canopy.take_avoids
#print axioms Xinghan.Plane.Canopy.coins_join
#print axioms Xinghan.Plane.Canopy.price_undo
#print axioms Xinghan.Plane.Canopy.price_print
#print axioms Xinghan.Plane.Canopy.coin_pair
#print axioms Xinghan.Plane.Canopy.bounded_pair
#print axioms Xinghan.Plane.Canopy.in_pool
#print axioms Xinghan.Plane.Canopy.chip_total
#print axioms Xinghan.Plane.Canopy.pool_step
#print axioms Xinghan.Plane.Canopy.pool_bound
#print axioms Xinghan.Plane.Canopy.bank_join
#print axioms Xinghan.Plane.Canopy.missing_one
#print axioms Xinghan.Plane.Canopy.omission_step
#print axioms Xinghan.Plane.Canopy.omission_iter
#print axioms Xinghan.Plane.Canopy.accepted_iff
#print axioms Xinghan.Plane.Canopy.common_price
#print axioms Xinghan.Plane.Canopy.less_block
#print axioms Xinghan.Plane.Canopy.block_bound
#print axioms Xinghan.Plane.Canopy.density_suffices
#print axioms Xinghan.Plane.Canopy.head_spot
#print axioms Xinghan.Plane.Canopy.down_l
#print axioms Xinghan.Plane.Canopy.down_r
#print axioms Xinghan.Plane.Canopy.branches_count
#print axioms Xinghan.Plane.Canopy.count_spots
#print axioms Xinghan.Plane.Canopy.spot_grows
#print axioms Xinghan.Plane.Canopy.same_site
#print axioms Xinghan.Plane.Canopy.grow_undo
#print axioms Xinghan.Plane.Canopy.member_opt
#print axioms Xinghan.Plane.Canopy.grow_marked
#print axioms Xinghan.Plane.Canopy.highlight_inj
#print axioms Xinghan.Plane.Canopy.garden_uniform
#print axioms Xinghan.Plane.Canopy.count_marked
#print axioms Xinghan.Plane.Canopy.growth_step
#print axioms Xinghan.Plane.Canopy.lot_deg
#print axioms Xinghan.Plane.Canopy.lot_lower
#print axioms Xinghan.Plane.Canopy.into_pool
#print axioms Xinghan.Plane.Canopy.full_growth
#print axioms Xinghan.Plane.Canopy.first_order
#print axioms Xinghan.Plane.Canopy.beats_power
#print axioms Xinghan.Plane.Canopy.compare_bound
#print axioms Xinghan.Plane.Canopy.density_necessary
#print axioms Xinghan.Plane.Canopy.density_iff
#print axioms Xinghan.Plane.Canopy.in_weld
#print axioms Xinghan.Plane.Canopy.weld_size
#print axioms Xinghan.Plane.Canopy.apply_gate
#print axioms Xinghan.Plane.Canopy.reports_run
#print axioms Xinghan.Plane.Canopy.run_unique
#print axioms Xinghan.Plane.Canopy.reports_len
#print axioms Xinghan.Plane.Canopy.report_count
#print axioms Xinghan.Plane.Canopy.reads
#print axioms Xinghan.Plane.Canopy.menu_size
#print axioms Xinghan.Plane.Canopy.script_size
#print axioms Xinghan.Plane.Canopy.fits_script
#print axioms Xinghan.Plane.Canopy.all_listed
#print axioms Xinghan.Plane.Canopy.run_reports
#print axioms Xinghan.Plane.Canopy.menu_iff
#print axioms Xinghan.Plane.Canopy.overlap_iff
#print axioms Xinghan.Plane.Canopy.pair_accepted
#print axioms Xinghan.Plane.Canopy.audience_sum
#print axioms Xinghan.Plane.Canopy.one_total
#print axioms Xinghan.Plane.Canopy.overlap_sum
#print axioms Xinghan.Plane.Canopy.first_census
#print axioms Xinghan.Plane.Canopy.second_census
#print axioms Xinghan.Plane.Canopy.second_lower
#print axioms Xinghan.Plane.Canopy.pay_pairs
#print axioms Xinghan.Plane.Canopy.second_upper
#print axioms Xinghan.Plane.Canopy.fraction_floor
#print axioms Xinghan.Plane.Canopy.unconditional
#print axioms Xinghan.Plane.Canopy.fit_deg
#print axioms Xinghan.Plane.Canopy.earlier_le
#print axioms Xinghan.Plane.Canopy.up_append
#print axioms Xinghan.Plane.Canopy.up_length
#print axioms Xinghan.Plane.Canopy.up_print
#print axioms Xinghan.Plane.Canopy.expose
#print axioms Xinghan.Plane.Canopy.locate
#print axioms Xinghan.Plane.Canopy.unplug
#print axioms Xinghan.Plane.Canopy.compare_parts
#print axioms Xinghan.Plane.Canopy.fill_run
#print axioms Xinghan.Plane.Canopy.both_runs
#print axioms Xinghan.Plane.Canopy.rotate_digit
#print axioms Xinghan.Plane.Canopy.atRoot_card
#print axioms Xinghan.Plane.Canopy.common_witness
#print axioms Xinghan.Plane.Canopy.overlap_ways
#print axioms Xinghan.Plane.Canopy.ways_positive
#print axioms Xinghan.Plane.Canopy.cut_parts
#print axioms Xinghan.Plane.Canopy.ext_parts
#print axioms Xinghan.Plane.Canopy.couple
#print axioms Xinghan.Plane.Canopy.uncouple
#print axioms Xinghan.Plane.Canopy.splice_unique
#print axioms Xinghan.Plane.Canopy.joined_count
#print axioms Xinghan.Plane.Canopy.factor_ways
#print axioms Xinghan.Plane.Canopy.factor_iff
#print axioms Xinghan.Plane.Canopy.print_weight
#print axioms Xinghan.Plane.Canopy.found_print
#print axioms Xinghan.Plane.Canopy.amount_iff
#print axioms Xinghan.Plane.Canopy.pair_equal
#print axioms Xinghan.Plane.Canopy.as_pair
#print axioms Xinghan.Plane.Canopy.print_socket
#print axioms Xinghan.Plane.Canopy.isolate
#print axioms Xinghan.Plane.Canopy.same_ways
#print axioms Xinghan.Plane.Canopy.triple_ways
#print axioms Xinghan.Plane.Canopy.twice_local
#print axioms Xinghan.Plane.Canopy.block_length
#print axioms Xinghan.Plane.Canopy.block_distinct
#print axioms Xinghan.Plane.Canopy.in_both
#print axioms Xinghan.Plane.Canopy.pool_join
#print axioms Xinghan.Plane.Canopy.divide_pool
#print axioms Xinghan.Plane.Canopy.bill_cons
#print axioms Xinghan.Plane.Canopy.sum_triple
#print axioms Xinghan.Plane.Canopy.price_triple
#print axioms Xinghan.Plane.Canopy.price_one
#print axioms Xinghan.Plane.Canopy.price_le
#print axioms Xinghan.Plane.Canopy.price_square
#print axioms Xinghan.Plane.Canopy.bill_square
#print axioms Xinghan.Plane.Canopy.unroll
#print axioms Xinghan.Plane.Canopy.price_exact
#print axioms Xinghan.Plane.Canopy.price_cap
#print axioms Xinghan.Plane.Canopy.bill_pos
#print axioms Xinghan.Plane.Canopy.tuned_iff
#print axioms Xinghan.Plane.Canopy.tuned_sum
#print axioms Xinghan.Plane.Canopy.probe_sum
#print axioms Xinghan.Plane.Canopy.tuned_cost
#print axioms Xinghan.Plane.Canopy.small_prices
#print axioms Xinghan.Plane.Canopy.probe_loss
#print axioms Xinghan.Plane.Canopy.repeated_cost
#print axioms Xinghan.Plane.Canopy.stored_cost
#print axioms Xinghan.Plane.Canopy.valid_stake
#print axioms Xinghan.Plane.Canopy.probe_budget
#print axioms Xinghan.Plane.Canopy.count_only
#print axioms Xinghan.Plane.Canopy.unavoidable_loss
#print axioms Xinghan.Plane.Canopy.sufficient_ratio
#print axioms Xinghan.Plane.Canopy.six_barrier
#print axioms Xinghan.Plane.Canopy.raw_impossible
#print axioms Xinghan.Plane.Canopy.four_lengths
#print axioms Xinghan.Plane.Canopy.small_four
#print axioms Xinghan.Plane.Canopy.four_swap
#print axioms Xinghan.Plane.Canopy.tile_len
#print axioms Xinghan.Plane.Canopy.four_codes
#print axioms Xinghan.Plane.Canopy.pair_diff
#print axioms Xinghan.Plane.Canopy.unequal_local
#print axioms Xinghan.Plane.Canopy.one_zip
#print axioms Xinghan.Plane.Canopy.tile_tail
#print axioms Xinghan.Plane.Canopy.tile_state
#print axioms Xinghan.Plane.Canopy.locally_equal
#print axioms Xinghan.Plane.Canopy.bundle_cons
#print axioms Xinghan.Plane.Canopy.in_both_tiles
#print axioms Xinghan.Plane.Canopy.sum_tiles
#print axioms Xinghan.Plane.Canopy.price_tiles
#print axioms Xinghan.Plane.Canopy.price_tile
#print axioms Xinghan.Plane.Canopy.unroll_tile
#print axioms Xinghan.Plane.Canopy.exact_tile_fee
#print axioms Xinghan.Plane.Canopy.meter_mean
#print axioms Xinghan.Plane.Canopy.tile_square
#print axioms Xinghan.Plane.Canopy.bundle_square
#print axioms Xinghan.Plane.Canopy.tile_coins
#print axioms Xinghan.Plane.Canopy.meter_loss
#print axioms Xinghan.Plane.Canopy.tiles_cost
#print axioms Xinghan.Plane.Canopy.meter_cost
#print axioms Xinghan.Plane.Canopy.meter_budget
#print axioms Xinghan.Plane.Canopy.bias
#print axioms Xinghan.Plane.Canopy.trace_step
#print axioms Xinghan.Plane.Canopy.scan_append
#print axioms Xinghan.Plane.Canopy.statistics_append
#print axioms Xinghan.Plane.Canopy.same_observation
#print axioms Xinghan.Plane.Canopy.ratio_arith
#print axioms Xinghan.Plane.Canopy.ratio_power
#print axioms Xinghan.Plane.Canopy.blind_barrier
#print axioms Xinghan.Plane.Canopy.observation_blind
#print axioms Xinghan.Plane.Canopy.memory_limit
#print axioms Xinghan.Plane.Canopy.no_fixed_window
#print axioms Xinghan.Plane.Canopy.width_join
#print axioms Xinghan.Plane.Canopy.width_tips
#print axioms Xinghan.Plane.Canopy.graft_size
#print axioms Xinghan.Plane.Canopy.forest_size
#print axioms Xinghan.Plane.Canopy.forest_cat
#print axioms Xinghan.Plane.Canopy.forest_cut
#print axioms Xinghan.Plane.Canopy.single_run
#print axioms Xinghan.Plane.Canopy.unmount
#print axioms Xinghan.Plane.Canopy.mount
#print axioms Xinghan.Plane.Canopy.graft_iff
#print axioms Xinghan.Plane.Canopy.forest_tips
#print axioms Xinghan.Plane.Canopy.seam_cut
#print axioms Xinghan.Plane.Canopy.seam_fit
#print axioms Xinghan.Plane.Canopy.seam_degree
#print axioms Xinghan.Plane.Canopy.outside_length
#print axioms Xinghan.Plane.Canopy.seam_join
#print axioms Xinghan.Plane.Canopy.seam_iff
#print axioms Xinghan.Plane.Canopy.graft_exists
#print axioms Xinghan.Plane.Canopy.inside_open
#print axioms Xinghan.Plane.Canopy.outside_open
#print axioms Xinghan.Plane.Canopy.plus_rename
#print axioms Xinghan.Plane.Canopy.flip_rename
#print axioms Xinghan.Plane.Canopy.rename_two
#print axioms Xinghan.Plane.Canopy.rename_run
#print axioms Xinghan.Plane.Canopy.rename_forest
#print axioms Xinghan.Plane.Canopy.inside_sym
#print axioms Xinghan.Plane.Canopy.outside_sym
#print axioms Xinghan.Plane.Canopy.stem_run
#print axioms Xinghan.Plane.Canopy.root_vec
#print axioms Xinghan.Plane.Canopy.forest_vec
#print axioms Xinghan.Plane.Canopy.inside_vec
#print axioms Xinghan.Plane.Canopy.two_inside
#print axioms Xinghan.Plane.Canopy.stem_full
#print axioms Xinghan.Plane.Canopy.two_seam
#print axioms Xinghan.Plane.Canopy.smaller_caps
#print axioms Xinghan.Plane.Canopy.remove_two
#print axioms Xinghan.Plane.Canopy.sign_square
#print axioms Xinghan.Plane.Canopy.sign_app
#print axioms Xinghan.Plane.Canopy.vary_app
#print axioms Xinghan.Plane.Canopy.vary_congr
#print axioms Xinghan.Plane.Canopy.vary_sum
#print axioms Xinghan.Plane.Canopy.vary_times
#print axioms Xinghan.Plane.Canopy.times_vary
#print axioms Xinghan.Plane.Canopy.mate_twice
#print axioms Xinghan.Plane.Canopy.mate_signs
#print axioms Xinghan.Plane.Canopy.sum_mate
#print axioms Xinghan.Plane.Canopy.scripts_expand
#print axioms Xinghan.Plane.Canopy.scripts_length
#print axioms Xinghan.Plane.Canopy.vary_self
#print axioms Xinghan.Plane.Canopy.pulse_prod
#print axioms Xinghan.Plane.Canopy.pulse_sum
#print axioms Xinghan.Plane.Canopy.at_weld
#print axioms Xinghan.Plane.Canopy.at_fork
#print axioms Xinghan.Plane.Canopy.run_sign
#print axioms Xinghan.Plane.Canopy.readAt_sign
#print axioms Xinghan.Plane.Canopy.fork_rule
#print axioms Xinghan.Plane.Canopy.vary_add
#print axioms Xinghan.Plane.Canopy.vary_leaf
#print axioms Xinghan.Plane.Canopy.vary_left
#print axioms Xinghan.Plane.Canopy.vary_right
#print axioms Xinghan.Plane.Canopy.vary_read
#print axioms Xinghan.Plane.Canopy.forest_parts
#print axioms Xinghan.Plane.Canopy.along_cons
#print axioms Xinghan.Plane.Canopy.vary_out
#print axioms Xinghan.Plane.Canopy.vary_in
#print axioms Xinghan.Plane.Canopy.forest_change
#print axioms Xinghan.Plane.Canopy.pulse_nonneg
#print axioms Xinghan.Plane.Canopy.pulse_positive
#print axioms Xinghan.Plane.Canopy.inside_nn
#print axioms Xinghan.Plane.Canopy.inside_pos
#print axioms Xinghan.Plane.Canopy.inside_change
#print axioms Xinghan.Plane.Canopy.vary_signed
#print axioms Xinghan.Plane.Canopy.signed_self
#print axioms Xinghan.Plane.Canopy.slot_self
#print axioms Xinghan.Plane.Canopy.total3_sub
#print axioms Xinghan.Plane.Canopy.total3_congr
#print axioms Xinghan.Plane.Canopy.total3_toX
#print axioms Xinghan.Plane.Canopy.total3_toY
#print axioms Xinghan.Plane.Canopy.flank_self
#print axioms Xinghan.Plane.Canopy.vary_mid
#print axioms Xinghan.Plane.Canopy.outside_nn
#print axioms Xinghan.Plane.Canopy.outside_pos
#print axioms Xinghan.Plane.Canopy.total3_vary
#print axioms Xinghan.Plane.Canopy.total3_slot
#print axioms Xinghan.Plane.Canopy.outside_change
#print axioms Xinghan.Plane.Canopy.inner_law
#print axioms Xinghan.Plane.Canopy.outer_law
#print axioms Xinghan.Plane.Canopy.four_relation
#print axioms Xinghan.Plane.Canopy.alternating_exit
#print axioms Xinghan.Plane.Canopy.third_cases
#print axioms Xinghan.Plane.Canopy.three_left
#print axioms Xinghan.Plane.Canopy.three_right
#print axioms Xinghan.Plane.Canopy.two_forms
#print axioms Xinghan.Plane.Canopy.meet_forms
#print axioms Xinghan.Plane.Canopy.three_seam
#print axioms Xinghan.Plane.Canopy.remove_three
#print axioms Xinghan.Plane.Canopy.remove_one
#print axioms Xinghan.Plane.Canopy.remove_short
#print axioms Xinghan.Plane.Canopy.nxt_cycle
#print axioms Xinghan.Plane.Canopy.around_five
#print axioms Xinghan.Plane.Canopy.fill_cycle
#print axioms Xinghan.Plane.Canopy.cycle_or_spread
#print axioms Xinghan.Plane.Canopy.spread_neighbors
#print axioms Xinghan.Plane.Canopy.two_neighbor_conflict
#print axioms Xinghan.Plane.Canopy.all_or_meet
#print axioms Xinghan.Plane.Canopy.wheel_meet
#print axioms Xinghan.Plane.Canopy.tag_swap
#print axioms Xinghan.Plane.Canopy.register_swap
#print axioms Xinghan.Plane.Canopy.register_symm
#print axioms Xinghan.Plane.Canopy.register_nn
#print axioms Xinghan.Plane.Canopy.register_pos
#print axioms Xinghan.Plane.Canopy.registers_equal
#print axioms Xinghan.Plane.Canopy.register_or
#print axioms Xinghan.Plane.Canopy.five_current
#print axioms Xinghan.Plane.Canopy.slide_cap_deg
#print axioms Xinghan.Plane.Canopy.triangle_turn
#print axioms Xinghan.Plane.Canopy.slide_cap_run
#print axioms Xinghan.Plane.Canopy.rebase_deg
#print axioms Xinghan.Plane.Canopy.rebase_run
#print axioms Xinghan.Plane.Canopy.shift_caps
#print axioms Xinghan.Plane.Canopy.shift_symm
#print axioms Xinghan.Plane.Canopy.shift_four
#print axioms Xinghan.Plane.Canopy.next_tag
#print axioms Xinghan.Plane.Canopy.shift_register
#print axioms Xinghan.Plane.Canopy.stem_one
#print axioms Xinghan.Plane.Canopy.stem_two
#print axioms Xinghan.Plane.Canopy.one_cap
#print axioms Xinghan.Plane.Canopy.next_cap
#print axioms Xinghan.Plane.Canopy.caps_from_trees
#print axioms Xinghan.Plane.Canopy.move_spokes
#print axioms Xinghan.Plane.Canopy.move_empty
#print axioms Xinghan.Plane.Canopy.gate_of_three
#print axioms Xinghan.Plane.Canopy.one_spoke
#print axioms Xinghan.Plane.Canopy.spokes_adjacent
#print axioms Xinghan.Plane.Canopy.last_turn
#print axioms Xinghan.Plane.Canopy.right_branch
#print axioms Xinghan.Plane.Canopy.wheel_adjacent
#print axioms Xinghan.Plane.Canopy.wheel_inner_run
#print axioms Xinghan.Plane.Canopy.wheel_inner
#print axioms Xinghan.Plane.Canopy.insert_tip
#print axioms Xinghan.Plane.Canopy.reverse_pair
#print axioms Xinghan.Plane.Canopy.fan_interface
#print axioms Xinghan.Plane.Canopy.wheel_outer_run
#print axioms Xinghan.Plane.Canopy.wheel_outer
#print axioms Xinghan.Plane.Canopy.four_seam
#print axioms Xinghan.Plane.Canopy.remove_four
#print axioms Xinghan.Plane.Canopy.skip_all
#print axioms Xinghan.Plane.Canopy.circle_forces_star
#print axioms Xinghan.Plane.Canopy.only_obstruction
#print axioms Xinghan.Plane.Canopy.no_wheel
#print axioms Xinghan.Plane.Canopy.star_seam
#print axioms Xinghan.Plane.Canopy.stiff
#print axioms Xinghan.Plane.Canopy.shared_reverse
#print axioms Xinghan.Plane.Canopy.shared_back
#print axioms Xinghan.Plane.Canopy.all_stiff
#print axioms Xinghan.Plane.Canopy.rigid_suffices
#print axioms Xinghan.Plane.Canopy.rigid_iff
#print axioms Xinghan.Plane.Pairing.run_count
#print axioms Xinghan.Plane.Pairing.lap_iff
#print axioms Xinghan.Plane.Pairing.twice
#print axioms Xinghan.Plane.Pairing.Perfect.flat
#print axioms Xinghan.Plane.Pairing.Parity.flat
#print axioms Xinghan.Plane.Pairing.Sheet.around
#print axioms Xinghan.Plane.Pairing.Cover.sheet
#print axioms Xinghan.Plane.Pairing.paint_cross
#print axioms Xinghan.Plane.Pairing.paint_rule
#print axioms Xinghan.Plane.Pairing.Cover.tait
#print axioms Xinghan.Plane.Pairing.read_paint
#print axioms Xinghan.Plane.Pairing.read_rule
#print axioms Xinghan.Plane.Pairing.read_cross
#print axioms Xinghan.Plane.Pairing.selected_perfect
#print axioms Xinghan.Plane.Pairing.extract
#print axioms Xinghan.Plane.Pairing.recover_edges
#print axioms Xinghan.Plane.Pairing.Sheet.parity
#print axioms Xinghan.Plane.Pairing.write_cover
#print axioms Xinghan.Plane.Pairing.selected_colors
#print axioms Xinghan.Plane.Pairing.phase_rule
#print axioms Xinghan.Plane.Pairing.phase_colors
#print axioms Xinghan.Plane.Pairing.bits_rule
#print axioms Xinghan.Plane.Pairing.bits_colors
#print axioms Xinghan.Plane.Pairing.origin_part
#print axioms Xinghan.Plane.Pairing.jump
#print axioms Xinghan.Plane.Pairing.Sheet.slide
#print axioms Xinghan.Plane.Pairing.Sheet.agree
#print axioms Xinghan.Plane.Pairing.Sheet.unique
#print axioms Xinghan.Plane.Pairing.Cover.prescribe
#print axioms Xinghan.Plane.Pairing.record_inj
#print axioms Xinghan.Plane.Pairing.record_surj
#print axioms Xinghan.Plane.Pairing.count_exact
#print axioms Xinghan.Plane.Pairing.double
#print axioms Xinghan.Plane.Pairing.Sent.zero
#print axioms Xinghan.Plane.Pairing.Sent.add
#print axioms Xinghan.Plane.Pairing.Sent.mul
#print axioms Xinghan.Plane.Pairing.Sent.sum
#print axioms Xinghan.Plane.Pairing.adj_sym
#print axioms Xinghan.Plane.Pairing.pair_flip
#print axioms Xinghan.Plane.Pairing.face_pair
#print axioms Xinghan.Plane.Pairing.edge_pair
#print axioms Xinghan.Plane.Pairing.hop_pair
#print axioms Xinghan.Plane.Pairing.along
#print axioms Xinghan.Plane.Pairing.Sent.vanish
#print axioms Xinghan.Plane.Pairing.to_home
#print axioms Xinghan.Plane.Pairing.home_eq
#print axioms Xinghan.Plane.Pairing.home_probe
#print axioms Xinghan.Plane.Pairing.concentrate
#print axioms Xinghan.Plane.Pairing.sent_iff
#print axioms Xinghan.Plane.Pairing.lit_bit
#print axioms Xinghan.Plane.Pairing.use_eq
#print axioms Xinghan.Plane.Pairing.Sent.select
#print axioms Xinghan.Plane.Pairing.end_sum
#print axioms Xinghan.Plane.Pairing.node_mark
#print axioms Xinghan.Plane.Pairing.Cover.send
#print axioms Xinghan.Plane.Pairing.fixed_iff
#print axioms Xinghan.Plane.Pairing.as_home
#print axioms Xinghan.Plane.Pairing.card_at
#print axioms Xinghan.Plane.Pairing.blocks_iff
#print axioms Xinghan.Plane.Pairing.match_iff
#print axioms Xinghan.Plane.Pairing.mate_iff
#print axioms Xinghan.Plane.Pairing.matching_iff
#print axioms Xinghan.Plane.Pairing.real_plane_of_matching
#print axioms Xinghan.Plane.Pairing.total_mass
#print axioms Xinghan.Plane.Pairing.pair_split
#print axioms Xinghan.Plane.Pairing.members_odd
#print axioms Xinghan.Plane.Pairing.outside
#print axioms Xinghan.Plane.Pairing.no_share
#print axioms Xinghan.Plane.Pairing.adjacent_mem
#print axioms Xinghan.Plane.Pairing.part_count
#print axioms Xinghan.Plane.Pairing.part_parity
#print axioms Xinghan.Plane.Pairing.budget
#print axioms Xinghan.Plane.Pairing.no_single_exit
#print axioms Xinghan.Plane.Pairing.three_out
#print axioms Xinghan.Plane.Pairing.even_sites
#print axioms Xinghan.Plane.Pairing.use_back
#print axioms Xinghan.Plane.Pairing.costs_one
#print axioms Xinghan.Plane.Pairing.one_source
#print axioms Xinghan.Plane.Pairing.sum_cost
#print axioms Xinghan.Plane.Pairing.counting
#print axioms Xinghan.Plane.Pairing.get_simple
#print axioms Xinghan.Plane.Pairing.options_nonempty
#print axioms Xinghan.Plane.Pairing.back_option
#print axioms Xinghan.Plane.Pairing.agreed_same
#print axioms Xinghan.Plane.Pairing.use_agreed
#print axioms Xinghan.Plane.Pairing.accepted_iff
#print axioms Xinghan.Plane.Pairing.accept_back
#print axioms Xinghan.Plane.Pairing.accept_both
#print axioms Xinghan.Plane.Pairing.at_most_one
#print axioms Xinghan.Plane.Pairing.at_least_one
#print axioms Xinghan.Plane.Pairing.avoid_next
#print axioms Xinghan.Plane.Pairing.lift_match
#print axioms Xinghan.Plane.Pairing.avoid_two
#print axioms Xinghan.Plane.Pairing.first_match
#print axioms Xinghan.Plane.Pairing.through_edge
#print axioms Xinghan.Plane.Pairing.cancels
#print axioms Xinghan.Plane.Pairing.OddTest.changes
#print axioms Xinghan.Plane.Pairing.OddTest.previous
#print axioms Xinghan.Plane.Pairing.OddTest.has_gate
#print axioms Xinghan.Plane.Pairing.blocks_all
#print axioms Xinghan.Plane.Pairing.veto
#print axioms Xinghan.Plane.Pairing.two_tests
#print axioms Xinghan.Plane.Pairing.two_gates
#print axioms Xinghan.Plane.Pairing.touches
#print axioms Xinghan.Plane.Pairing.OddTest.endpoints
#print axioms Xinghan.Plane.Pairing.OddTest.exit_forces
#print axioms Xinghan.Plane.Pairing.OddTest.saturated
#print axioms Xinghan.Plane.Pairing.downward
#print axioms Xinghan.Plane.Pairing.foot_sum
#print axioms Xinghan.Plane.Pairing.OddTest.odd_foot
#print axioms Xinghan.Plane.Pairing.OddTest.three_spokes
#print axioms Xinghan.Plane.Pairing.one_missed
#print axioms Xinghan.Plane.Pairing.avoid_saturation
#print axioms Xinghan.Plane.Marginal.Network.back
#print axioms Xinghan.Plane.Marginal.rev_sum
#print axioms Xinghan.Plane.Marginal.cut_compl
#print axioms Xinghan.Plane.Marginal.cut_one
#print axioms Xinghan.Plane.Marginal.Integral.mixed
#print axioms Xinghan.Plane.Marginal.Ensemble.pos
#print axioms Xinghan.Plane.Marginal.Ensemble.entry
#print axioms Xinghan.Plane.Marginal.Ensemble.uses
#print axioms Xinghan.Plane.Marginal.Ensemble.cut_mean
#print axioms Xinghan.Plane.Marginal.bound_one
#print axioms Xinghan.Plane.Marginal.inlet
#print axioms Xinghan.Plane.Marginal.find_match
#print axioms Xinghan.Plane.Marginal.seats_found
#print axioms Xinghan.Plane.Marginal.Seats.dst
#print axioms Xinghan.Plane.Marginal.Seats.owner
#print axioms Xinghan.Plane.Marginal.Seats.other
#print axioms Xinghan.Plane.Marginal.Seats.active
#print axioms Xinghan.Plane.Marginal.Seats.orient
#print axioms Xinghan.Plane.Marginal.Seats.rev_eq
#print axioms Xinghan.Plane.Marginal.Seats.uses
#print axioms Xinghan.Plane.Marginal.Seats.pure
#print axioms Xinghan.Plane.Marginal.supported
#print axioms Xinghan.Plane.Marginal.Mixed.take_out
#print axioms Xinghan.Plane.Marginal.less_somewhere
#print axioms Xinghan.Plane.Marginal.Feasible.even
#print axioms Xinghan.Plane.Marginal.odd_other
#print axioms Xinghan.Plane.Marginal.Proper.other
#print axioms Xinghan.Plane.Marginal.outside
#print axioms Xinghan.Plane.Marginal.slack
#print axioms Xinghan.Plane.Marginal.bound_pos
#print axioms Xinghan.Plane.Marginal.find_step
#print axioms Xinghan.Plane.Marginal.Step.split_eq
#print axioms Xinghan.Plane.Marginal.Step.blend
#print axioms Xinghan.Plane.Marginal.Step.totals
#print axioms Xinghan.Plane.Marginal.Step.loads
#print axioms Xinghan.Plane.Marginal.Step.edge_cut
#print axioms Xinghan.Plane.Marginal.Step.feasible
#print axioms Xinghan.Plane.Marginal.Step.progress
#print axioms Xinghan.Plane.Marginal.from_tight
#print axioms Xinghan.Plane.Marginal.proj_mem
#print axioms Xinghan.Plane.Marginal.proj_out
#print axioms Xinghan.Plane.Marginal.proj_inj
#print axioms Xinghan.Plane.Marginal.proj_none
#print axioms Xinghan.Plane.Marginal.proj_some
#print axioms Xinghan.Plane.Marginal.clip_in
#print axioms Xinghan.Plane.Marginal.clip_to
#print axioms Xinghan.Plane.Marginal.clip_loop
#print axioms Xinghan.Plane.Marginal.inside_mass
#print axioms Xinghan.Plane.Marginal.clip_mass
#print axioms Xinghan.Plane.Marginal.new_mass
#print axioms Xinghan.Plane.Marginal.clip_cut
#print axioms Xinghan.Plane.Marginal.clip_load
#print axioms Xinghan.Plane.Marginal.preimage_size
#print axioms Xinghan.Plane.Marginal.preimage_cut
#print axioms Xinghan.Plane.Marginal.reduced
#print axioms Xinghan.Plane.Marginal.contract
#print axioms Xinghan.Plane.Marginal.Pick.agree
#print axioms Xinghan.Plane.Marginal.pick_one
#print axioms Xinghan.Plane.Marginal.one_cross
#print axioms Xinghan.Plane.Marginal.one_reverse
#print axioms Xinghan.Plane.Marginal.joint_swap
#print axioms Xinghan.Plane.Marginal.joint_pick
#print axioms Xinghan.Plane.Marginal.joint_live
#print axioms Xinghan.Plane.Marginal.joint_same
#print axioms Xinghan.Plane.Marginal.joint_nn
#print axioms Xinghan.Plane.Marginal.joint_row
#print axioms Xinghan.Plane.Marginal.joint_col
#print axioms Xinghan.Plane.Marginal.left_table
#print axioms Xinghan.Plane.Marginal.right_table
#print axioms Xinghan.Plane.Marginal.load_here
#print axioms Xinghan.Plane.Marginal.glued_integral
#print axioms Xinghan.Plane.Marginal.combine
#print axioms Xinghan.Plane.Marginal.decompose
#print axioms Xinghan.Plane.Marginal.each_end
#print axioms Xinghan.Plane.Marginal.Integral.count
#print axioms Xinghan.Plane.Marginal.Integral.feasible
#print axioms Xinghan.Plane.Marginal.mixed_iff
#print axioms Xinghan.Plane.Marginal.local_mass
#print axioms Xinghan.Plane.Marginal.three_edges
#print axioms Xinghan.Plane.Marginal.no_loop
#print axioms Xinghan.Plane.Marginal.third_cut
#print axioms Xinghan.Plane.Marginal.thirds_on_plane
#print axioms Xinghan.Plane.Marginal.chosen_iff
#print axioms Xinghan.Plane.Marginal.chosen_perfect
#print axioms Xinghan.Plane.Marginal.Ensemble.charge_mean
#print axioms Xinghan.Plane.Marginal.Ensemble.below
#print axioms Xinghan.Plane.Marginal.charge_nn
#print axioms Xinghan.Plane.Marginal.Ensemble.tight_on
#print axioms Xinghan.Plane.Marginal.price_lt
#print axioms Xinghan.Plane.Marginal.price_three
#print axioms Xinghan.Plane.Marginal.pressure_third
#print axioms Xinghan.Plane.Marginal.pressure_nn
#print axioms Xinghan.Plane.Marginal.pressure_full
#print axioms Xinghan.Plane.Marginal.failure_cost
#print axioms Xinghan.Plane.Marginal.bill_mean
#print axioms Xinghan.Plane.Marginal.select_below
#print axioms Xinghan.Plane.Marginal.restrained_pass
#print axioms Xinghan.Plane.Marginal.three_pass
#print axioms Xinghan.Plane.Marginal.many_tests
#print axioms Xinghan.Plane.Marginal.at_most_three
#print axioms Xinghan.Plane.Marginal.three_tests
#print axioms Xinghan.Plane.Marginal.five_fives
#print axioms Xinghan.Plane.Marginal.budget_cover
#print axioms Xinghan.Plane.Marginal.cut_le_size
#print axioms Xinghan.Plane.Marginal.sixth_cut
#print axioms Xinghan.Plane.Marginal.rest_load
#print axioms Xinghan.Plane.Marginal.at_least_five
#print axioms Xinghan.Plane.Marginal.sixth
#print axioms Xinghan.Plane.Marginal.rest_preserves
#print axioms Xinghan.Plane.Marginal.rest_bill
#print axioms Xinghan.Plane.Marginal.equality_rule
#print axioms Xinghan.Plane.Marginal.expense_mean
#print axioms Xinghan.Plane.Marginal.missed
#print axioms Xinghan.Plane.Marginal.exact_expense
#print axioms Xinghan.Plane.Marginal.ends_only
#print axioms Xinghan.Plane.Marginal.extreme
#print axioms Xinghan.Plane.Marginal.signed_cut
#print axioms Xinghan.Plane.Marginal.no_integer
#print axioms Xinghan.Plane.Marginal.signed_gap
#print axioms Xinghan.Plane.Marginal.signed_middle
#print axioms Xinghan.Plane.Marginal.critical_family
#print axioms Xinghan.Plane.Marginal.signed_family
#print axioms Xinghan.Plane.Marginal.six_fives
#print axioms Xinghan.Plane.Marginal.Incompatible.swap
#print axioms Xinghan.Plane.Marginal.Leg.flip
#print axioms Xinghan.Plane.Marginal.leg_forced
#print axioms Xinghan.Plane.Marginal.no_repeat
#print axioms Xinghan.Plane.Marginal.two_routes
#print axioms Xinghan.Plane.Marginal.one_route
#print axioms Xinghan.Plane.Marginal.common_pair
#print axioms Xinghan.Plane.Marginal.Bank.reverse
#print axioms Xinghan.Plane.Marginal.Bank.reindex
#print axioms Xinghan.Plane.Marginal.Bank.tally
#print axioms Xinghan.Plane.Marginal.Bank.count
#print axioms Xinghan.Plane.Marginal.bank_five
#print axioms Xinghan.Plane.Marginal.avg_below
#print axioms Xinghan.Plane.Marginal.has_wide
#print axioms Xinghan.Plane.Marginal.Wide.rev
#print axioms Xinghan.Plane.Marginal.Narrow.rev
#print axioms Xinghan.Plane.Marginal.Bank.inlet
#print axioms Xinghan.Plane.Marginal.has_narrow
#print axioms Xinghan.Plane.Marginal.idle_even
#print axioms Xinghan.Plane.Marginal.idle_sum
#print axioms Xinghan.Plane.Marginal.idle_zero
#print axioms Xinghan.Plane.Marginal.idle_split
#print axioms Xinghan.Plane.Marginal.same_bank
#print axioms Xinghan.Plane.Marginal.tight_le_two
#print axioms Xinghan.Plane.Marginal.one_source
#print axioms Xinghan.Plane.Marginal.preserve
#print axioms Xinghan.Plane.Marginal.between_swap
#print axioms Xinghan.Plane.Marginal.cut_union
#print axioms Xinghan.Plane.Marginal.add_site
#print axioms Xinghan.Plane.Marginal.enclose
#print axioms Xinghan.Plane.Marginal.Shut.other
#print axioms Xinghan.Plane.Marginal.bank_part
#print axioms Xinghan.Plane.Marginal.wide_slots
#print axioms Xinghan.Plane.Marginal.narrow_slots
#print axioms Xinghan.Plane.Marginal.total_even
#print axioms Xinghan.Plane.Marginal.exactly_two
#print axioms Xinghan.Plane.Marginal.find_pair
#print axioms Xinghan.Plane.Marginal.Segment.flip
#print axioms Xinghan.Plane.Marginal.marks_single
#print axioms Xinghan.Plane.Marginal.twin_of_set
#print axioms Xinghan.Plane.Marginal.remaining
#print axioms Xinghan.Plane.Marginal.three_ways
#print axioms Xinghan.Plane.Marginal.Segment.local_eq
#print axioms Xinghan.Plane.Marginal.Segment.out_value
#print axioms Xinghan.Plane.Marginal.Integral.regular_all
#print axioms Xinghan.Plane.Marginal.regular.pieces
#print axioms Xinghan.Plane.Marginal.regular.whole
#print axioms Xinghan.Plane.Marginal.compatible
#print axioms Xinghan.Plane.Marginal.joining
#print axioms Xinghan.Plane.Marginal.two_out
#print axioms Xinghan.Plane.Marginal.common_middle
#print axioms Xinghan.Plane.Marginal.integrate_bits
#print axioms Xinghan.Plane.Marginal.turn_sum
#print axioms Xinghan.Plane.Marginal.delta_turn
#print axioms Xinghan.Plane.Marginal.constantFace.product
#print axioms Xinghan.Plane.Marginal.signal_reverse
#print axioms Xinghan.Plane.Marginal.constantFace.all
#print axioms Xinghan.Plane.Marginal.constantFace.flux
#print axioms Xinghan.Plane.Marginal.sum_pairbit
#print axioms Xinghan.Plane.Marginal.bit_zero
#print axioms Xinghan.Plane.Marginal.product_rule
#print axioms Xinghan.Plane.Marginal.crossing
#print axioms Xinghan.Plane.Marginal.independent
#print axioms Xinghan.Plane.Marginal.TracePair.rev
#print axioms Xinghan.Plane.Marginal.TracePair.equal
#print axioms Xinghan.Plane.Marginal.shared
#print axioms Xinghan.Plane.Marginal.trace_triangle
#print axioms Xinghan.Plane.Marginal.delta_rev
#print axioms Xinghan.Plane.Marginal.narrow_bit
#print axioms Xinghan.Plane.Marginal.trace_exists
#print axioms Xinghan.Plane.Marginal.even_patch
#print axioms Xinghan.Plane.Marginal.delta_regular
#print axioms Xinghan.Plane.Marginal.Segment.port
#print axioms Xinghan.Plane.Marginal.Segment.even_local
#print axioms Xinghan.Plane.Marginal.Segment.rev_local
#print axioms Xinghan.Plane.Marginal.Segment.lift
#print axioms Xinghan.Plane.Marginal.Realizes.off
#print axioms Xinghan.Plane.Marginal.Realizes.inside
#print axioms Xinghan.Plane.Marginal.flux_restrict
#print axioms Xinghan.Plane.Marginal.separated
#print axioms Xinghan.Plane.Marginal.Twin.valid
#print axioms Xinghan.Plane.Marginal.get_routes
#print axioms Xinghan.Plane.Marginal.routes_other
#print axioms Xinghan.Plane.Marginal.no_polar_five
#print axioms Xinghan.Plane.Marginal.range_five
#print axioms Xinghan.Plane.Marginal.middle_five
#print axioms Xinghan.Plane.Marginal.critical_five
#print axioms Xinghan.Plane.Marginal.six_together
#print axioms Xinghan.Plane.Marginal.remnant_cut
#print axioms Xinghan.Plane.Marginal.remnant_load
#print axioms Xinghan.Plane.Marginal.share_iff
#print axioms Xinghan.Plane.Marginal.room_two
#print axioms Xinghan.Plane.Marginal.ceiling
#print axioms Xinghan.Plane.Marginal.full_share
#print axioms Xinghan.Plane.Marginal.zero_opposite
#print axioms Xinghan.Plane.Marginal.positive_edge
#print axioms Xinghan.Plane.Marginal.partner_iff
#print axioms Xinghan.Plane.Marginal.of_perfect
#print axioms Xinghan.Plane.Marginal.two_paints
#print axioms Xinghan.Plane.Marginal.second_rule
#print axioms Xinghan.Plane.Marginal.second_perfect
#print axioms Xinghan.Plane.Marginal.pair_colours
#print axioms Xinghan.Plane.Marginal.share_colours
#print axioms Xinghan.Plane.Marginal.chosen_bits
#print axioms Xinghan.Plane.Marginal.graph_iff_share
#print axioms Xinghan.Plane.Marginal.price_mono
#print axioms Xinghan.Plane.Marginal.finite_ceiling
#print axioms Xinghan.Plane.Marginal.third_iff
#print axioms Xinghan.Plane.Marginal.real_plane_of_third
#print axioms Xinghan.Plane.Marginal.threshold
#print axioms Xinghan.Plane.Marginal.price_nn
#print axioms Xinghan.Plane.Marginal.attain_price
#print axioms Xinghan.Plane.Marginal.bottleneck_or_third
#print axioms Xinghan.Plane.Marginal.tilt_one
#print axioms Xinghan.Plane.Marginal.tilt_zero
#print axioms Xinghan.Plane.Marginal.tilt_pos
#print axioms Xinghan.Plane.Marginal.tilt_cut
#print axioms Xinghan.Plane.Marginal.on_three
#print axioms Xinghan.Plane.Marginal.blocked_size
#print axioms Xinghan.Plane.Marginal.rigid_three
#print axioms Xinghan.Plane.Marginal.rigid_full
#print axioms Xinghan.Plane.Marginal.rigid_iff
#print axioms Xinghan.Plane.Marginal.advance_iff
#print axioms Xinghan.Plane.Marginal.has_edge
#print axioms Xinghan.Plane.Marginal.rechoose
#print axioms Xinghan.Plane.Marginal.blocked_on
#print axioms Xinghan.Plane.Marginal.unique_on
#print axioms Xinghan.Plane.Marginal.thin_contact
#print axioms Xinghan.Plane.Marginal.pivot
#print axioms Xinghan.Plane.Marginal.skip
#print axioms Xinghan.Plane.Marginal.skip_below
#print axioms Xinghan.Plane.Marginal.failure_blocks
#print axioms Xinghan.Plane.Marginal.best_exists
#print axioms Xinghan.Plane.Marginal.best_exit
#print axioms Xinghan.Plane.Marginal.strict_price
#print axioms Xinghan.Plane.Marginal.raise_share
#print axioms Xinghan.Plane.Marginal.small_implies_four
#print axioms Xinghan.Plane.Frontier.links_last
#print axioms Xinghan.Plane.Frontier.proper_turn
#print axioms Xinghan.Plane.Frontier.turn_size
#print axioms Xinghan.Plane.Frontier.turn_set
#print axioms Xinghan.Plane.Frontier.two_items
#print axioms Xinghan.Plane.Frontier.spread
#print axioms Xinghan.Plane.Frontier.reads.sound
#print axioms Xinghan.Plane.Frontier.less_ink
#print axioms Xinghan.Plane.Frontier.spare
#print axioms Xinghan.Plane.Frontier.fresh
#print axioms Xinghan.Plane.Frontier.Score.step
#print axioms Xinghan.Plane.Frontier.ear_set
#print axioms Xinghan.Plane.Frontier.fold_set
#print axioms Xinghan.Plane.Frontier.rich
#print axioms Xinghan.Plane.Frontier.rich_all
#print axioms Xinghan.Plane.Frontier.fan_size
#print axioms Xinghan.Plane.Frontier.fan_simple
#print axioms Xinghan.Plane.Frontier.fan_reads
#print axioms Xinghan.Plane.Frontier.reads_end
#print axioms Xinghan.Plane.Frontier.reads_offset
#print axioms Xinghan.Plane.Frontier.offset_size
#print axioms Xinghan.Plane.Frontier.hub_size
#print axioms Xinghan.Plane.Frontier.center_fan
#print axioms Xinghan.Plane.Frontier.hub_iff
#print axioms Xinghan.Plane.Frontier.lost_colour
#print axioms Xinghan.Plane.Frontier.root_spin
#print axioms Xinghan.Plane.Frontier.root_pop
#print axioms Xinghan.Plane.Frontier.root_join
#print axioms Xinghan.Plane.Frontier.root_change
#print axioms Xinghan.Plane.Frontier.replace_ink
#print axioms Xinghan.Plane.Frontier.bud
#print axioms Xinghan.Plane.Frontier.Five.change
#print axioms Xinghan.Plane.Frontier.spin_word
#print axioms Xinghan.Plane.Frontier.Five.spin
#print axioms Xinghan.Plane.Frontier.pop_word
#print axioms Xinghan.Plane.Frontier.join_word
#print axioms Xinghan.Plane.Frontier.Five.pop
#print axioms Xinghan.Plane.Frontier.Five.join
#print axioms Xinghan.Plane.Frontier.Four.spin
#print axioms Xinghan.Plane.Frontier.Four.change
#print axioms Xinghan.Plane.Frontier.Four.join
#print axioms Xinghan.Plane.Frontier.Four.pop
#print axioms Xinghan.Plane.Frontier.small_turn
#print axioms Xinghan.Plane.Frontier.small_change
#print axioms Xinghan.Plane.Frontier.small_pop
#print axioms Xinghan.Plane.Frontier.Probe.lower
#print axioms Xinghan.Plane.Frontier.Safe.spin
#print axioms Xinghan.Plane.Frontier.Safe.change
#print axioms Xinghan.Plane.Frontier.Safe.pop
#print axioms Xinghan.Plane.Frontier.Safe.join
#print axioms Xinghan.Plane.Frontier.safe_pass
#print axioms Xinghan.Plane.Frontier.five_pass
#print axioms Xinghan.Plane.Frontier.four_items
#print axioms Xinghan.Plane.Frontier.five_items
#print axioms Xinghan.Plane.Frontier.Elementary.spin
#print axioms Xinghan.Plane.Frontier.Elementary.diag
#print axioms Xinghan.Plane.Frontier.Elementary.fanPair
#print axioms Xinghan.Plane.Frontier.W5.shift
#print axioms Xinghan.Plane.Frontier.Simple.legal
#print axioms Xinghan.Plane.Frontier.eleven
#print axioms Xinghan.Plane.Frontier.five_exact
#print axioms Xinghan.Plane.Frontier.covers_iff_five
#print axioms Xinghan.Plane.Frontier.visible
#print axioms Xinghan.Plane.Frontier.vacancy_iff
#print axioms Xinghan.Plane.Frontier.actual_hub
#print axioms Xinghan.Plane.Frontier.view_turn
#print axioms Xinghan.Plane.Frontier.main_pair
#print axioms Xinghan.Plane.Frontier.block_join
#print axioms Xinghan.Plane.Frontier.block_pop
#print axioms Xinghan.Plane.Frontier.due_to_return
#print axioms Xinghan.Plane.Frontier.cut_ready
#print axioms Xinghan.Plane.Frontier.hypothetical
#print axioms Xinghan.Plane.Frontier.offset_simple
#print axioms Xinghan.Plane.Frontier.one_changed
#print axioms Xinghan.Plane.Frontier.change_of_covers
#print axioms Xinghan.Plane.Frontier.one_step
#print axioms Xinghan.Plane.Frontier.one_step_iff
#print axioms Xinghan.Plane.Frontier.real_plane_of_step
#print axioms Xinghan.Plane.Frontier.swap_whole
#print axioms Xinghan.Plane.Frontier.swap_one
#print axioms Xinghan.Plane.Frontier.act_first
#print axioms Xinghan.Plane.Frontier.cancel_act
#print axioms Xinghan.Plane.Frontier.parity_flip
#print axioms Xinghan.Plane.Frontier.opposite
#print axioms Xinghan.Plane.Frontier.moment_zero
#print axioms Xinghan.Plane.Frontier.swap_far
#print axioms Xinghan.Plane.Frontier.pinned_flip
#print axioms Xinghan.Plane.Frontier.pinned_zero
#print axioms Xinghan.Plane.Frontier.weight_sum
#print axioms Xinghan.Plane.Frontier.on_grid
#print axioms Xinghan.Plane.Frontier.grid_zero
#print axioms Xinghan.Plane.Frontier.six_ext
#print axioms Xinghan.Plane.Frontier.Patch.rename_eq
#print axioms Xinghan.Plane.Frontier.Patch.blank
#print axioms Xinghan.Plane.Frontier.Patch.relabel
#print axioms Xinghan.Plane.Frontier.hue_ext
#print axioms Xinghan.Plane.Frontier.opposite_bit
#print axioms Xinghan.Plane.Frontier.opposite_again
#print axioms Xinghan.Plane.Frontier.clean_grid
#print axioms Xinghan.Plane.Frontier.Patch.partner
#print axioms Xinghan.Plane.Frontier.Patch.trapped
#print axioms Xinghan.Plane.Frontier.Patch.eliminate
#print axioms Xinghan.Plane.Frontier.weave_eq
#print axioms Xinghan.Plane.Frontier.forced
#print axioms Xinghan.Plane.Frontier.read_grid
#print axioms Xinghan.Plane.Frontier.width_grid
#print axioms Xinghan.Plane.Frontier.woven
#print axioms Xinghan.Plane.Frontier.Patch.test000101
#print axioms Xinghan.Plane.Frontier.Patch.test001001
#print axioms Xinghan.Plane.Frontier.Patch.test001010
#print axioms Xinghan.Plane.Frontier.Patch.test001011
#print axioms Xinghan.Plane.Frontier.Patch.test001101
#print axioms Xinghan.Plane.Frontier.Patch.test010001
#print axioms Xinghan.Plane.Frontier.Patch.test010010
#print axioms Xinghan.Plane.Frontier.Patch.test010011
#print axioms Xinghan.Plane.Frontier.Patch.test010100
#print axioms Xinghan.Plane.Frontier.Patch.test010110
#print axioms Xinghan.Plane.Frontier.Patch.test010111
#print axioms Xinghan.Plane.Frontier.Patch.test011001
#print axioms Xinghan.Plane.Frontier.Patch.test011010
#print axioms Xinghan.Plane.Frontier.Patch.test011011
#print axioms Xinghan.Plane.Frontier.Patch.test011101
#print axioms Xinghan.Plane.Frontier.Patch.test010101
#print axioms Xinghan.Plane.Frontier.Patch.rigid
#print axioms Xinghan.Plane.Frontier.shared_relabel
#print axioms Xinghan.Plane.Frontier.Patch.lift
#print axioms Xinghan.Plane.Frontier.near_relabel
#print axioms Xinghan.Plane.Frontier.name_two
#print axioms Xinghan.Plane.Frontier.palette_exhaust
#print axioms Xinghan.Plane.Frontier.third_either
#print axioms Xinghan.Plane.Frontier.shift_third
#print axioms Xinghan.Plane.Frontier.make0
#print axioms Xinghan.Plane.Frontier.make1
#print axioms Xinghan.Plane.Frontier.make2
#print axioms Xinghan.Plane.Frontier.Patch.named
#print axioms Xinghan.Plane.Frontier.next0
#print axioms Xinghan.Plane.Frontier.next1
#print axioms Xinghan.Plane.Frontier.next2
#print axioms Xinghan.Plane.Frontier.next3
#print axioms Xinghan.Plane.Frontier.last0
#print axioms Xinghan.Plane.Frontier.last1
#print axioms Xinghan.Plane.Frontier.last2
#print axioms Xinghan.Plane.Frontier.last3
#print axioms Xinghan.Plane.Frontier.suffix_of_named
#print axioms Xinghan.Plane.Frontier.six_map
#print axioms Xinghan.Plane.Frontier.start_edge
#print axioms Xinghan.Plane.Frontier.all_of_named
#print axioms Xinghan.Plane.Frontier.Patch.intersection
#print axioms Xinghan.Plane.Frontier.weight_nonneg
#print axioms Xinghan.Plane.Frontier.weight_positive
#print axioms Xinghan.Plane.Frontier.Patch.positive
#print axioms Xinghan.Plane.Frontier.Patch.support
#print axioms Xinghan.Plane.Frontier.Patch.all_shared
#print axioms Xinghan.Plane.Frontier.Patch.characterize
#print axioms Xinghan.Plane.Frontier.Hex.near
#print axioms Xinghan.Plane.Frontier.turn_keeps
#print axioms Xinghan.Plane.Frontier.turns_keep
#print axioms Xinghan.Plane.Frontier.Hex.to_patch
#print axioms Xinghan.Plane.Frontier.sector_mem
#print axioms Xinghan.Plane.Frontier.sector_stable
#print axioms Xinghan.Plane.Frontier.table_stable
#print axioms Xinghan.Plane.Frontier.sector_profile
#print axioms Xinghan.Plane.Frontier.fits
#print axioms Xinghan.Plane.Frontier.fill
#print axioms Xinghan.Plane.Frontier.cut_both
#print axioms Xinghan.Plane.Frontier.two_iff
#print axioms Xinghan.Plane.Frontier.gap_small
#print axioms Xinghan.Plane.Frontier.law_criterion
#print axioms Xinghan.Plane.Frontier.sector_exit
#print axioms Xinghan.Plane.Frontier.double_profile
#print axioms Xinghan.Plane.Frontier.double_shared
#print axioms Xinghan.Plane.Frontier.Patch.window_eq
#print axioms Xinghan.Plane.Frontier.Patch.signed_window
#print axioms Xinghan.Plane.Frontier.Patch.negative_window
#print axioms Xinghan.Plane.Frontier.Patch.twin
#print axioms Xinghan.Plane.Frontier.apart_of_same
#print axioms Xinghan.Plane.Frontier.shade_first
#print axioms Xinghan.Plane.Frontier.shade_second
#print axioms Xinghan.Plane.Frontier.shade_else
#print axioms Xinghan.Plane.Frontier.shade_restore
#print axioms Xinghan.Plane.Frontier.shade_last
#print axioms Xinghan.Plane.Frontier.shade_proper
#print axioms Xinghan.Plane.Frontier.shade_read
#print axioms Xinghan.Plane.Frontier.unseat
#print axioms Xinghan.Plane.Frontier.permits_first
#print axioms Xinghan.Plane.Frontier.permits_last
#print axioms Xinghan.Plane.Frontier.rest_mem
#print axioms Xinghan.Plane.Frontier.raw_mem
#print axioms Xinghan.Plane.Frontier.count_shades
#print axioms Xinghan.Plane.Frontier.entry_prod
#print axioms Xinghan.Plane.Frontier.signed_products
#print axioms Xinghan.Plane.Frontier.pinned_iff
#print axioms Xinghan.Plane.Frontier.positive_lane
#print axioms Xinghan.Plane.Frontier.factor_window
#print axioms Xinghan.Plane.Frontier.stuck
#print axioms Xinghan.Plane.Frontier.stuckRight
#print axioms Xinghan.Plane.Frontier.bad_factor
#print axioms Xinghan.Plane.Frontier.site_identity
#print axioms Xinghan.Plane.Frontier.negative_rest
#print axioms Xinghan.Plane.Frontier.excluded_neighbour
#print axioms Xinghan.Plane.Frontier.two_blocks
#print axioms Xinghan.Plane.Frontier.blocks_left
#print axioms Xinghan.Plane.Frontier.blocks_right
#print axioms Xinghan.Plane.Frontier.closed_table
#print axioms Xinghan.Plane.Frontier.two_thin
#print axioms Xinghan.Plane.Frontier.isolated_site
#print axioms Xinghan.Plane.Frontier.move_one
#print axioms Xinghan.Plane.Frontier.Patch.one_move
#print axioms Xinghan.Plane.Frontier.Patch.two_moves
#print axioms Xinghan.Plane.Frontier.frozen_open
#print axioms Xinghan.Plane.Frontier.Patch.complete
#print axioms Xinghan.Plane.Frontier.Patch.sector_count
#print axioms Xinghan.Plane.Frontier.Patch.sector_apart
#print axioms Xinghan.Plane.Frontier.Patch.sector_entries
#print axioms Xinghan.Plane.Frontier.Patch.sector_sum
#print axioms Xinghan.Plane.Frontier.Patch.opposite
#print axioms Xinghan.Plane.Frontier.entry_range
#print axioms Xinghan.Plane.Frontier.score_range
#print axioms Xinghan.Plane.Frontier.product_floor
#print axioms Xinghan.Plane.Frontier.debt
#print axioms Xinghan.Plane.Frontier.Patch.required_debt
#print axioms Xinghan.Plane.Frontier.Patch.rim_block
#print axioms Xinghan.Plane.Frontier.diamond_return
#print axioms Xinghan.Plane.Frontier.sector_free
#print axioms Xinghan.Plane.Frontier.chain_mono
#print axioms Xinghan.Plane.Frontier.ink_mono
#print axioms Xinghan.Plane.Frontier.site_step
#print axioms Xinghan.Plane.Frontier.Thin.without_site
#print axioms Xinghan.Plane.Frontier.Thin.spare_colour
#print axioms Xinghan.Plane.Frontier.Thin.add_site
#print axioms Xinghan.Plane.Frontier.exterior_return
#print axioms Xinghan.Plane.Frontier.actual_left
#print axioms Xinghan.Plane.Frontier.actual_right
#print axioms Xinghan.Plane.Frontier.pin_after
#print axioms Xinghan.Plane.Frontier.pin_before
#print axioms Xinghan.Plane.Frontier.Patch.rigid_corner
#print axioms Xinghan.Plane.Frontier.Lines.inside
#print axioms Xinghan.Plane.Frontier.closed_union
#print axioms Xinghan.Plane.Frontier.closed_complement
#print axioms Xinghan.Plane.Frontier.Lines.whole_colour
#print axioms Xinghan.Plane.Frontier.union_whole
#print axioms Xinghan.Plane.Frontier.line_space
#print axioms Xinghan.Plane.Frontier.ten_ext
#print axioms Xinghan.Plane.Frontier.right_wedge
#print axioms Xinghan.Plane.Frontier.fill_turn
#print axioms Xinghan.Plane.Frontier.fill_reverse
#print axioms Xinghan.Plane.Frontier.circle_rule
#print axioms Xinghan.Plane.Frontier.disk_two
#print axioms Xinghan.Plane.Frontier.disk_mirror
#print axioms Xinghan.Plane.Frontier.Stalled.turn
#print axioms Xinghan.Plane.Frontier.Stalled.reverse
#print axioms Xinghan.Plane.Frontier.Stalled.renamed
#print axioms Xinghan.Plane.Frontier.Stalled.obstruction
#print axioms Xinghan.Plane.Frontier.Stalled.lines
#print axioms Xinghan.Plane.Frontier.Stalled.snag
#print axioms Xinghan.Plane.Frontier.Lines.protected
#print axioms Xinghan.Plane.Frontier.Snag.escape
#print axioms Xinghan.Plane.Frontier.Snag.halt
#print axioms Xinghan.Plane.Frontier.pivot_run
#print axioms Xinghan.Plane.Frontier.Stalled.change_ten
#print axioms Xinghan.Plane.Frontier.pass0102010212
#print axioms Xinghan.Plane.Frontier.pass0101021212
#print axioms Xinghan.Plane.Frontier.Snag.single
#print axioms Xinghan.Plane.Frontier.pass0202021213
#print axioms Xinghan.Plane.Frontier.pass0101213132
#print axioms Xinghan.Plane.Frontier.Lines.named_arc
#print axioms Xinghan.Plane.Frontier.whole_three
#print axioms Xinghan.Plane.Frontier.pass0202121232
#print axioms Xinghan.Plane.Frontier.pass0202023232
#print axioms Xinghan.Plane.Frontier.first_distinct
#print axioms Xinghan.Plane.Frontier.Stalled.nearby
#print axioms Xinghan.Plane.Frontier.next_anchor
#print axioms Xinghan.Plane.Frontier.Stalled.same_odds
#print axioms Xinghan.Plane.Frontier.stripes_join
#print axioms Xinghan.Plane.Frontier.striped_exit
#print axioms Xinghan.Plane.Frontier.anchored_exit
#print axioms Xinghan.Plane.Frontier.anchor_return
#print axioms Xinghan.Plane.Frontier.anchored_rim
#print axioms Xinghan.Plane.Frontier.root_start
#print axioms Xinghan.Plane.Frontier.quotient_step
#print axioms Xinghan.Plane.Frontier.RootedMap.extend
#print axioms Xinghan.Plane.Frontier.roots_mem
#print axioms Xinghan.Plane.Frontier.all_roots
#print axioms Xinghan.Plane.Frontier.level_same
#print axioms Xinghan.Plane.Frontier.draw_fibres
#print axioms Xinghan.Plane.Frontier.four_idem
#print axioms Xinghan.Plane.Frontier.four_in
#print axioms Xinghan.Plane.Frontier.onRim_eq
#print axioms Xinghan.Plane.Frontier.offRim_eq
#print axioms Xinghan.Plane.Frontier.along_indices
#print axioms Xinghan.Plane.Frontier.same_forward
#print axioms Xinghan.Plane.Frontier.four_drawn
#print axioms Xinghan.Plane.Frontier.no_apex_on_rim
#print axioms Xinghan.Plane.Frontier.rim_lift
#print axioms Xinghan.Plane.Frontier.no_chords
#print axioms Xinghan.Plane.Frontier.order_break
#print axioms Xinghan.Plane.Frontier.interlace_order
#print axioms Xinghan.Plane.Frontier.chord_path
#print axioms Xinghan.Plane.Frontier.path_chord
#print axioms Xinghan.Plane.Frontier.apex_fixed
#print axioms Xinghan.Plane.Frontier.apex_image
#print axioms Xinghan.Plane.Frontier.apex_order
#print axioms Xinghan.Plane.Frontier.apex_disk
#print axioms Xinghan.Plane.Frontier.still_on
#print axioms Xinghan.Plane.Frontier.unchanged
#print axioms Xinghan.Plane.Frontier.consecutive
#print axioms Xinghan.Plane.Frontier.apex_split
#print axioms Xinghan.Plane.Frontier.apex_arc
#print axioms Xinghan.Plane.Frontier.JoinedCore.expand
#print axioms Xinghan.Plane.Frontier.JoinedCore.gathered
#print axioms Xinghan.Plane.Frontier.outside_gather
#print axioms Xinghan.Plane.Frontier.JoinedCore.drawing
#print axioms Xinghan.Plane.Frontier.Surrounds.apex
#print axioms Xinghan.Plane.Frontier.Surrounds.arc
#print axioms Xinghan.Plane.Frontier.Surrounds.hexagon
#print axioms Xinghan.Plane.Frontier.gather_avoids
#print axioms Xinghan.Plane.Frontier.gather_different
#print axioms Xinghan.Plane.Frontier.JoinedCore.smaller
#print axioms Xinghan.Plane.Frontier.outside_same
#print axioms Xinghan.Plane.Frontier.even_hit
#print axioms Xinghan.Plane.Frontier.fill_surround
#print axioms Xinghan.Plane.Frontier.petal_mem
#print axioms Xinghan.Plane.Frontier.Petals.radial
#print axioms Xinghan.Plane.Frontier.petals_have
#print axioms Xinghan.Plane.Frontier.Petals.core
#print axioms Xinghan.Plane.Frontier.Petals.surround
#print axioms Xinghan.Plane.Frontier.five_ind
#print axioms Xinghan.Plane.Frontier.fill_pattern
#print axioms Xinghan.Plane.Frontier.insert_x
#print axioms Xinghan.Plane.Frontier.insert_p
#print axioms Xinghan.Plane.Frontier.insert_far
#print axioms Xinghan.Plane.Frontier.side_fits
#print axioms Xinghan.Plane.Frontier.internal_fits
#print axioms Xinghan.Plane.Frontier.restore_all
#print axioms Xinghan.Plane.Frontier.no_free_petals
#print axioms Xinghan.Plane.Frontier.BothWays.mirror
#print axioms Xinghan.Plane.Frontier.shared_corner
#print axioms Xinghan.Plane.Frontier.shared_pair
#print axioms Xinghan.Plane.Frontier.two_possibilities
#print axioms Xinghan.Plane.Frontier.four_ext
#print axioms Xinghan.Plane.Frontier.align_square
#print axioms Xinghan.Plane.Frontier.mix_square
#print axioms Xinghan.Plane.Frontier.row_neg
#print axioms Xinghan.Plane.Frontier.col_neg
#print axioms Xinghan.Plane.Frontier.square_ways
#print axioms Xinghan.Plane.Frontier.Cap.separate
#print axioms Xinghan.Plane.Frontier.Cap.ways
#print axioms Xinghan.Plane.Frontier.four_in_set
#print axioms Xinghan.Plane.Frontier.four_mem
#print axioms Xinghan.Plane.Frontier.SquareBand.support
#print axioms Xinghan.Plane.Frontier.small_edge
#print axioms Xinghan.Plane.Frontier.SquareBand.tight
#print axioms Xinghan.Plane.Frontier.SquareBand.step
#print axioms Xinghan.Plane.Frontier.SquareBand.far
#print axioms Xinghan.Plane.Frontier.SquareBand.cap
#print axioms Xinghan.Plane.Frontier.agreeOn.align
#print axioms Xinghan.Plane.Frontier.glue_fence
#print axioms Xinghan.Plane.Frontier.agree_square
#print axioms Xinghan.Plane.Frontier.SquareBand.pairs
#print axioms Xinghan.Plane.Frontier.no_square_fence
#print axioms Xinghan.Plane.Frontier.in_pocket
#print axioms Xinghan.Plane.Frontier.pocket_avoid
#print axioms Xinghan.Plane.Frontier.pocket_exit
#print axioms Xinghan.Plane.Frontier.pocket_short
#print axioms Xinghan.Plane.Frontier.four_inj
#print axioms Xinghan.Plane.Frontier.Petals.off
#print axioms Xinghan.Plane.Frontier.Petals.band
#print axioms Xinghan.Plane.Frontier.Petals.mouth_inj
#print axioms Xinghan.Plane.Frontier.Petals.near_contact
#print axioms Xinghan.Plane.Frontier.Petals.short_chord
#print axioms Xinghan.Plane.Frontier.same_set
#print axioms Xinghan.Plane.Frontier.Petals.around
#print axioms Xinghan.Plane.Frontier.Petals.shift
#print axioms Xinghan.Plane.Frontier.even_spot_named
#print axioms Xinghan.Plane.Frontier.Petals.joints
#print axioms Xinghan.Plane.Frontier.no_petals
#print axioms Xinghan.Plane.Frontier.corner_key
#print axioms Xinghan.Plane.Frontier.back_walk
#print axioms Xinghan.Plane.Frontier.back_corner
#print axioms Xinghan.Plane.Frontier.lift_corner
#print axioms Xinghan.Plane.Frontier.lift_face
#print axioms Xinghan.Plane.Frontier.project_face
#print axioms Xinghan.Plane.Frontier.corner_region
#print axioms Xinghan.Plane.Frontier.parts_push
#print axioms Xinghan.Plane.Frontier.parts_le
#print axioms Xinghan.Plane.Frontier.parts_more
#print axioms Xinghan.Plane.Frontier.corner_reach
#print axioms Xinghan.Plane.Frontier.corner_components
#print axioms Xinghan.Plane.Frontier.corner_faces
#print axioms Xinghan.Plane.Frontier.corner_edges
#print axioms Xinghan.Plane.Frontier.corner_old_node
#print axioms Xinghan.Plane.Frontier.corner_triangle
#print axioms Xinghan.Plane.Frontier.corner_nodes
#print axioms Xinghan.Plane.Frontier.corner_planar
#print axioms Xinghan.Plane.Frontier.withEdge_back
#print axioms Xinghan.Plane.Frontier.withEdge_names
#print axioms Xinghan.Plane.Frontier.add_corner
#print axioms Xinghan.Plane.Frontier.corner_clean
#print axioms Xinghan.Plane.Frontier.enlarge_net
#print axioms Xinghan.Plane.Frontier.maximal_net
#print axioms Xinghan.Plane.Frontier.MaximalNet.corner
#print axioms Xinghan.Plane.Frontier.MaximalNet.consecutive
#print axioms Xinghan.Plane.Frontier.no_double_face
#print axioms Xinghan.Plane.Frontier.double_dart
#print axioms Xinghan.Plane.Frontier.MaximalNet.common
#print axioms Xinghan.Plane.Frontier.out_symmetric
#print axioms Xinghan.Plane.Frontier.uncut_path
#print axioms Xinghan.Plane.Frontier.outside_walk
#print axioms Xinghan.Plane.Frontier.ApexRim.uncross
#print axioms Xinghan.Plane.Frontier.ApexRim.bypass
#print axioms Xinghan.Plane.Frontier.swap_walks
#print axioms Xinghan.Plane.Frontier.ApexRim.skip_left
#print axioms Xinghan.Plane.Frontier.ApexRim.shortcut
#print axioms Xinghan.Plane.Frontier.first_lap
#print axioms Xinghan.Plane.Frontier.Lap.distinct
#print axioms Xinghan.Plane.Frontier.Lap.wrap
#print axioms Xinghan.Plane.Frontier.Lap.full
#print axioms Xinghan.Plane.Frontier.FullFan.card
#print axioms Xinghan.Plane.Frontier.lap_labels
#print axioms Xinghan.Plane.Frontier.drawing_fan
#print axioms Xinghan.Plane.Frontier.MaximalNet.fan
#print axioms Xinghan.Plane.Frontier.MaximalNet.no_empty_square
#print axioms Xinghan.Plane.Frontier.MaximalNet.square_diagonal
#print axioms Xinghan.Plane.Frontier.mutual_mem
#print axioms Xinghan.Plane.Frontier.MaximalNet.other
#print axioms Xinghan.Plane.Frontier.resolve_mutual
#print axioms Xinghan.Plane.Frontier.no_mutual_edge
#print axioms Xinghan.Plane.Frontier.FullFan.next_five
#print axioms Xinghan.Plane.Frontier.FullFan.prev_five
#print axioms Xinghan.Plane.Frontier.FullFan.center_iff
#print axioms Xinghan.Plane.Frontier.FullFan.close_by
#print axioms Xinghan.Plane.Frontier.JointAt.notInner
#print axioms Xinghan.Plane.Frontier.JointAt.far
#print axioms Xinghan.Plane.Frontier.FullFan.all_joints
#print axioms Xinghan.Plane.Frontier.JointAt.fixed
#print axioms Xinghan.Plane.Frontier.JointAt.ends
#print axioms Xinghan.Plane.Frontier.joint_unique
#print axioms Xinghan.Plane.Frontier.FullFan.pair_joint
#print axioms Xinghan.Plane.Frontier.joint_next
#print axioms Xinghan.Plane.Frontier.base_mem
#print axioms Xinghan.Plane.Frontier.base_in
#print axioms Xinghan.Plane.Frontier.base_card
#print axioms Xinghan.Plane.Frontier.ExtraAt.fresh
#print axioms Xinghan.Plane.Frontier.extra_point
#print axioms Xinghan.Plane.Frontier.six_exact
#print axioms Xinghan.Plane.Frontier.ExtraAt.only
#print axioms Xinghan.Plane.Frontier.ExtraAt.ne_joint
#print axioms Xinghan.Plane.Frontier.ExtraAt.same
#print axioms Xinghan.Plane.Frontier.ExtraAt.sides
#print axioms Xinghan.Plane.Frontier.extra_inj
#print axioms Xinghan.Plane.Frontier.merge_even
#print axioms Xinghan.Plane.Frontier.merge_odd
#print axioms Xinghan.Plane.Frontier.merge_position
#print axioms Xinghan.Plane.Frontier.merge_injective
#print axioms Xinghan.Plane.Frontier.merge_step
#print axioms Xinghan.Plane.Frontier.exact_sector
#print axioms Xinghan.Plane.Frontier.build_ten
#print axioms Xinghan.Plane.Frontier.MaximalNet.five_exception
#print axioms Xinghan.Plane.Frontier.share_cap
#print axioms Xinghan.Plane.Frontier.cross_weight
#print axioms Xinghan.Plane.Frontier.weighted_bound
#print axioms Xinghan.Plane.Frontier.twelve_candidates
#print axioms Xinghan.Plane.Frontier.share_le
#print axioms Xinghan.Plane.Frontier.away_low
#print axioms Xinghan.Plane.Frontier.candidate_pos
#print axioms Xinghan.Plane.Frontier.deg_mass
#print axioms Xinghan.Plane.Frontier.upper_mass
#print axioms Xinghan.Plane.Frontier.sum_tiny
#print axioms Xinghan.Plane.Frontier.MaximalNet.candidate
#print axioms Xinghan.Plane.Frontier.MaximalNet.twelve
#print axioms Xinghan.Plane.Frontier.local_suffices
#print axioms Xinghan.Plane.Frontier.credit_needed
#print axioms Xinghan.Plane.Frontier.no_adjacent_credit
#print axioms Xinghan.Plane.Frontier.candidate_credit
#print axioms Xinghan.Plane.Frontier.MaximalNet.eighteen
#print axioms Xinghan.Plane.Frontier.signs_of_remaining
#print axioms Xinghan.Plane.Frontier.plane_of_remaining
#print axioms Xinghan.Plane.Frontier.same_side
#print axioms Xinghan.Plane.Frontier.ApexRim.along
#print axioms Xinghan.Plane.Frontier.ApexRim.through_zero
#print axioms Xinghan.Plane.Frontier.ApexRim.second_hit
#print axioms Xinghan.Plane.Frontier.FullFan.hit
#print axioms Xinghan.Plane.Frontier.opposite_part
#print axioms Xinghan.Plane.Frontier.MaximalNet.separator_degree
#print axioms Xinghan.Plane.Frontier.at_most_one_more
#print axioms Xinghan.Plane.Frontier.triangle_not_cut
#print axioms Xinghan.Plane.Frontier.MaximalNet.cut_large
#print axioms Xinghan.Plane.Frontier.MaximalNet.five_connected
#print axioms Xinghan.Plane.Frontier.in_pent
#print axioms Xinghan.Plane.Frontier.FiveBand.names
#print axioms Xinghan.Plane.Frontier.FiveBand.far
#print axioms Xinghan.Plane.Frontier.FiveBand.rotate
#print axioms Xinghan.Plane.Frontier.FiveBand.apex
#print axioms Xinghan.Plane.Frontier.FiveBand.tight
#print axioms Xinghan.Plane.Frontier.FiveCap.disk
#print axioms Xinghan.Plane.Frontier.FiveBand.cap
#print axioms Xinghan.Plane.Frontier.FiveCap.pivot
#print axioms Xinghan.Plane.Frontier.FiveCap.spare
#print axioms Xinghan.Plane.Frontier.FiveBand.good
#print axioms Xinghan.Plane.Frontier.spots_complete
#print axioms Xinghan.Plane.Frontier.spot_excludes
#print axioms Xinghan.Plane.Frontier.matching_trace
#print axioms Xinghan.Plane.Frontier.outer_four
#print axioms Xinghan.Plane.Frontier.some_spot
#print axioms Xinghan.Plane.Frontier.next_spots
#print axioms Xinghan.Plane.Frontier.spare_twin
#print axioms Xinghan.Plane.Frontier.only_spot
#print axioms Xinghan.Plane.Frontier.pivot_rows
#print axioms Xinghan.Plane.Frontier.pentCode.good
#print axioms Xinghan.Plane.Frontier.pentCode.pinned
#print axioms Xinghan.Plane.Frontier.pentCode.inj
#print axioms Xinghan.Plane.Frontier.pentCode.presents
#print axioms Xinghan.Plane.Frontier.pent_grid
#print axioms Xinghan.Plane.Frontier.code_rotate
#print axioms Xinghan.Plane.Frontier.pentCount.pos
#print axioms Xinghan.Plane.Frontier.trace_to_count
#print axioms Xinghan.Plane.Frontier.pent_never_negative
#print axioms Xinghan.Plane.Frontier.pent_transfer
#print axioms Xinghan.Plane.Frontier.FiveCap.current
#print axioms Xinghan.Plane.Frontier.meet_pentagon
#print axioms Xinghan.Plane.Frontier.MaximalNet.pentagon
#print axioms Xinghan.Plane.Frontier.extra_gather
#print axioms Xinghan.Plane.Frontier.both_centres
#print axioms Xinghan.Plane.Frontier.separator_no_three
#print axioms Xinghan.Plane.Frontier.SmallCut.only
#print axioms Xinghan.Plane.Frontier.SmallCut.no_triangle
#print axioms Xinghan.Plane.Frontier.five_positions
#print axioms Xinghan.Plane.Frontier.SmallCut.chain
#print axioms Xinghan.Plane.Frontier.cut_image
#print axioms Xinghan.Plane.Frontier.SmallCut.cycle
#print axioms Xinghan.Plane.Frontier.MaximalNet.fence_five
#print axioms Xinghan.Plane.Frontier.single_side
#print axioms Xinghan.Plane.Frontier.MaximalNet.internal_six
#print axioms Xinghan.Plane.Frontier.MaximalNet.small_cut_is_neighbourhood
#print axioms Xinghan.Plane.Frontier.MaximalNet.no_cut_at_edge
#print axioms Xinghan.Plane.Frontier.cut_pull
#print axioms Xinghan.Plane.Frontier.pull_fused
#print axioms Xinghan.Plane.Frontier.MaximalNet.safe_contraction
#print axioms Xinghan.Plane.Frontier.contraction_names
#print axioms Xinghan.Plane.Frontier.contraction_paint
#print axioms Xinghan.Plane.Frontier.split_paint
#print axioms Xinghan.Plane.Frontier.contraction_keeps
#print axioms Xinghan.Plane.Frontier.fork_restore
#print axioms Xinghan.Plane.Frontier.FullFan.kept
#print axioms Xinghan.Plane.Frontier.FullFan.joined
#print axioms Xinghan.Plane.Frontier.FullFan.arc
#print axioms Xinghan.Plane.Frontier.FullFan.new_friends
#print axioms Xinghan.Plane.Frontier.FullFan.raised
#print axioms Xinghan.Plane.Frontier.FullFan.rotate_five
#print axioms Xinghan.Plane.Frontier.FullFan.clear
#print axioms Xinghan.Plane.Frontier.MaximalNet.forbid_arc
#print axioms Xinghan.Plane.Frontier.MaximalNet.isolated_forbids_eight
#print axioms Xinghan.Plane.Frontier.MaximalNet.triple_forbids_seven
#print axioms Xinghan.Plane.Frontier.shift_code
#print axioms Xinghan.Plane.Frontier.two_shifts
#print axioms Xinghan.Plane.Frontier.shift_one_to_one
#print axioms Xinghan.Plane.Frontier.read_shift
#print axioms Xinghan.Plane.Frontier.read_relabel
#print axioms Xinghan.Plane.Frontier.change_mark
#print axioms Xinghan.Plane.Frontier.no_missing_mark
#print axioms Xinghan.Plane.Frontier.FullFan.omission
#print axioms Xinghan.Plane.Frontier.FullFan.mark_step
#print axioms Xinghan.Plane.Frontier.FullFan.as_cap
#print axioms Xinghan.Plane.Frontier.FullFan.one_number
#print axioms Xinghan.Plane.Frontier.lone_weight
#print axioms Xinghan.Plane.Frontier.FullFan.first_positive
#print axioms Xinghan.Plane.Frontier.FullFan.merge_iff
#print axioms Xinghan.Plane.Frontier.at_mark_unique
#print axioms Xinghan.Plane.Frontier.mark_matches
#print axioms Xinghan.Plane.Frontier.FullFan.same_marks
#print axioms Xinghan.Plane.Frontier.FullFan.fifteen
#print axioms Xinghan.Plane.Frontier.equalMarks.first
#print axioms Xinghan.Plane.Frontier.free_of_extension
#print axioms Xinghan.Plane.Frontier.FullFan.barrier
#print axioms Xinghan.Plane.Frontier.MaximalNet.isolated_barriers
#print axioms Xinghan.Plane.Frontier.change_twin
#print axioms Xinghan.Plane.Frontier.twin_weight
#print axioms Xinghan.Plane.Frontier.FiveCap.transfer
#print axioms Xinghan.Plane.Frontier.FiveCap.residual_constant
#print axioms Xinghan.Plane.Frontier.FullFan.exit_iff
#print axioms Xinghan.Plane.Frontier.FullFan.cap_of_drawing
#print axioms Xinghan.Plane.Frontier.pair_bound
#print axioms Xinghan.Plane.Frontier.FiveCap.excursion
#print axioms Xinghan.Plane.Frontier.FiveCap.flat_iff
#print axioms Xinghan.Plane.Frontier.FullFan.recovery
#print axioms Xinghan.Plane.Frontier.FullFan.strict_gain
#print axioms Xinghan.Plane.Frontier.FullFan.at_spoke
#print axioms Xinghan.Plane.Frontier.FullFan.arc_iff
#print axioms Xinghan.Plane.Frontier.FullFan.opens
#print axioms Xinghan.Plane.Frontier.FullFan.failure_iff
#print axioms Xinghan.Plane.Frontier.FullFan.test_at
#print axioms Xinghan.Plane.Frontier.two_pivots
#print axioms Xinghan.Plane.Frontier.FullFan.two_agree
#print axioms Xinghan.Plane.Frontier.FullFan.two_arc_test
#print axioms Xinghan.Plane.Frontier.turn₆_twice
#print axioms Xinghan.Plane.Frontier.turn₆_zero
#print axioms Xinghan.Plane.Frontier.Saturated.rename_eq
#print axioms Xinghan.Plane.Frontier.Saturated.relabel
#print axioms Xinghan.Plane.Frontier.Saturated.disk
#print axioms Xinghan.Plane.Frontier.Saturated.absent
#print axioms Xinghan.Plane.Frontier.Saturated.next
#print axioms Xinghan.Plane.Frontier.Saturated.rot
#print axioms Xinghan.Plane.Frontier.six_rotate_read
#print axioms Xinghan.Plane.Frontier.four_cells
#print axioms Xinghan.Plane.Frontier.Saturated.test000101
#print axioms Xinghan.Plane.Frontier.Saturated.test011011
#print axioms Xinghan.Plane.Frontier.Saturated.test010110
#print axioms Xinghan.Plane.Frontier.wide_cells
#print axioms Xinghan.Plane.Frontier.Saturated.test010101
#print axioms Xinghan.Plane.Frontier.Saturated.trioTurn1
#print axioms Xinghan.Plane.Frontier.Saturated.trioTurn2
#print axioms Xinghan.Plane.Frontier.Saturated.trioTurn3
#print axioms Xinghan.Plane.Frontier.Saturated.trioTurn4
#print axioms Xinghan.Plane.Frontier.Saturated.trioCompanionTurn1
#print axioms Xinghan.Plane.Frontier.Saturated.nestedTurn1
#print axioms Xinghan.Plane.Frontier.Saturated.nestedTurn2
#print axioms Xinghan.Plane.Frontier.Saturated.nestedTurn3
#print axioms Xinghan.Plane.Frontier.Saturated.laceTurn1
#print axioms Xinghan.Plane.Frontier.Saturated.laceTurn2
#print axioms Xinghan.Plane.Frontier.Saturated.laceTurn3
#print axioms Xinghan.Plane.Frontier.Saturated.laceTurn4
#print axioms Xinghan.Plane.Frontier.Saturated.laceTurn5
#print axioms Xinghan.Plane.Frontier.Saturated.complementary
#print axioms Xinghan.Plane.Frontier.Saturated.turn1
#print axioms Xinghan.Plane.Frontier.Saturated.turn2
#print axioms Xinghan.Plane.Frontier.Saturated.opposite_lace
#print axioms Xinghan.Plane.Frontier.Saturated.triangle_sum
#print axioms Xinghan.Plane.Frontier.Saturated.pair_sum
#print axioms Xinghan.Plane.Frontier.Saturated.crossing_split
#print axioms Xinghan.Plane.Frontier.Saturated.signed_law
#print axioms Xinghan.Plane.Frontier.FullFan.next_six
#print axioms Xinghan.Plane.Frontier.FullFan.prev_six
#print axioms Xinghan.Plane.Frontier.FullFan.rotate_six
#print axioms Xinghan.Plane.Frontier.FullFan.close_six
#print axioms Xinghan.Plane.Frontier.FullFan.near_six
#print axioms Xinghan.Plane.Frontier.FullFan.all_six
#print axioms Xinghan.Plane.Frontier.FullFan.saturated
#print axioms Xinghan.Plane.Frontier.FullFan.six_holes
#print axioms Xinghan.Plane.Frontier.FullFan.six_sector
#print axioms Xinghan.Plane.Frontier.six_pos
#print axioms Xinghan.Plane.Frontier.six_orbit_pos
#print axioms Xinghan.Plane.Frontier.six_nonnegative
#print axioms Xinghan.Plane.Frontier.Saturated.factor
#print axioms Xinghan.Plane.Frontier.Saturated.triple_turn
#print axioms Xinghan.Plane.Frontier.Saturated.triple_shift
#print axioms Xinghan.Plane.Frontier.Saturated.from_lace
#print axioms Xinghan.Plane.Frontier.Saturated.from_nested
#print axioms Xinghan.Plane.Frontier.Saturated.from_triple
#print axioms Xinghan.Plane.Frontier.Saturated.from_diameters
#print axioms Xinghan.Plane.Frontier.Saturated.short_gap
#print axioms Xinghan.Plane.Frontier.Saturated.triple_positive
#print axioms Xinghan.Plane.Frontier.Saturated.some_lace
#print axioms Xinghan.Plane.Frontier.Saturated.two_directions
#print axioms Xinghan.Plane.Frontier.Saturated.some_triple
#print axioms Xinghan.Plane.Frontier.FullFan.sector_routes
#print axioms Xinghan.Plane.Frontier.unhook_back
#print axioms Xinghan.Plane.Frontier.unhook_dart
#print axioms Xinghan.Plane.Frontier.insert_between
#print axioms Xinghan.Plane.Frontier.hook_chord
#print axioms Xinghan.Plane.Frontier.withEdge_comm
#print axioms Xinghan.Plane.Frontier.MaximalNet.exchange
#print axioms Xinghan.Plane.Frontier.preserve_fuse
#print axioms Xinghan.Plane.Frontier.fuse_on_extra
#print axioms Xinghan.Plane.Frontier.fold_contains
#print axioms Xinghan.Plane.Frontier.MaximalNet.two_pairs
#print axioms Xinghan.Plane.Frontier.same_after_erase
#print axioms Xinghan.Plane.Frontier.FullFan.force_triple
#print axioms Xinghan.Plane.Frontier.FullFan.force_nested
#print axioms Xinghan.Plane.Frontier.FullFan.two_of_three
#print axioms Xinghan.Plane.Frontier.undo_read
#print axioms Xinghan.Plane.Frontier.turn_twist
#print axioms Xinghan.Plane.Frontier.request_turn
#print axioms Xinghan.Plane.Frontier.request_weight
#print axioms Xinghan.Plane.Frontier.batch_request
#print axioms Xinghan.Plane.Frontier.all_requests
#print axioms Xinghan.Plane.Frontier.prefix_conservation
#print axioms Xinghan.Plane.Frontier.seven_ext
#print axioms Xinghan.Plane.Frontier.TriangleDisk.vacant
#print axioms Xinghan.Plane.Frontier.TriangleDisk.rename_eq
#print axioms Xinghan.Plane.Frontier.TriangleDisk.relabel
#print axioms Xinghan.Plane.Frontier.prefix7_eq
#print axioms Xinghan.Plane.Frontier.TriangleDisk.gate
#print axioms Xinghan.Plane.Frontier.TriangleDisk.cut
#print axioms Xinghan.Plane.Frontier.TriangleDisk.at0101202
#print axioms Xinghan.Plane.Frontier.TriangleDisk.at0121212
#print axioms Xinghan.Plane.Frontier.TriangleDisk.at0203013
#print axioms Xinghan.Plane.Frontier.TriangleDisk.at0202123
#print axioms Xinghan.Plane.Frontier.TriangleDisk.at0212132
#print axioms Xinghan.Plane.Frontier.TriangleDisk.at0202313
#print axioms Xinghan.Plane.Frontier.TriangleDisk.at0232302
#print axioms Xinghan.Plane.Frontier.TriangleDisk.at0203030
#print axioms Xinghan.Plane.Frontier.seven_nonnegative
#print axioms Xinghan.Plane.Frontier.TriangleDisk.pair_zero
#print axioms Xinghan.Plane.Frontier.TriangleDisk.excluded
#print axioms Xinghan.Plane.Frontier.seven_pos
#print axioms Xinghan.Plane.Frontier.TriangleDisk.no_lace
#print axioms Xinghan.Plane.Frontier.ring_step_index
#print axioms Xinghan.Plane.Frontier.ring_distinct
#print axioms Xinghan.Plane.Frontier.FullFan.forward
#print axioms Xinghan.Plane.Frontier.FullFan.backward
#print axioms Xinghan.Plane.Frontier.outerVertex.outside
#print axioms Xinghan.Plane.Frontier.FullFan.outer_ring
#print axioms Xinghan.Plane.Frontier.outer_next
#print axioms Xinghan.Plane.Frontier.outerVertex.separate
#print axioms Xinghan.Plane.Frontier.outerVertex.ends
#print axioms Xinghan.Plane.Frontier.outer_injective
#print axioms Xinghan.Plane.Frontier.outer_five
#print axioms Xinghan.Plane.Frontier.outer_bridge
#print axioms Xinghan.Plane.Frontier.in_three
#print axioms Xinghan.Plane.Frontier.PairOnSix.joined
#print axioms Xinghan.Plane.Frontier.PairOnSix.unique
#print axioms Xinghan.Plane.Frontier.PairOnSix.far
#print axioms Xinghan.Plane.Frontier.PairOnSix.sees
#print axioms Xinghan.Plane.Frontier.PairOnSix.links
#print axioms Xinghan.Plane.Frontier.PairOnSix.around
#print axioms Xinghan.Plane.Frontier.PairOnSix.patch
#print axioms Xinghan.Plane.Frontier.PairOnSix.internal
#print axioms Xinghan.Plane.Frontier.PairOnSix.shut
#print axioms Xinghan.Plane.Frontier.PairOnSix.as_disk
#print axioms Xinghan.Plane.Frontier.PairOnSix.disc
#print axioms Xinghan.Plane.Frontier.erase_three
#print axioms Xinghan.Plane.Frontier.PairOnSix.no_read
#print axioms Xinghan.Plane.Frontier.FullFan.pair_blocks
#print axioms Xinghan.Plane.Frontier.FullFan.four_starts
#print axioms Xinghan.Plane.Frontier.FullFan.no_three
#print axioms Xinghan.Plane.Frontier.FullFan.no_three_at
#print axioms Xinghan.Plane.Frontier.saturates_names
#print axioms Xinghan.Plane.Frontier.name_tally
#print axioms Xinghan.Plane.Frontier.name_factor
#print axioms Xinghan.Plane.Frontier.Saturated.unlabelled
#print axioms Xinghan.Plane.Frontier.side_patterns
#print axioms Xinghan.Plane.Frontier.even_side
#print axioms Xinghan.Plane.Frontier.inner_side
#print axioms Xinghan.Plane.Frontier.count_side
#print axioms Xinghan.Plane.Frontier.FullFan.side_iff
#print axioms Xinghan.Plane.Frontier.every_hole
#print axioms Xinghan.Plane.Frontier.FullFan.side_count
#print axioms Xinghan.Plane.Frontier.Saturated.odd_turn
#print axioms Xinghan.Plane.Frontier.Saturated.radial_one
#print axioms Xinghan.Plane.Frontier.Saturated.radial_rule
#print axioms Xinghan.Plane.Frontier.FullFan.radial_count
#print axioms Xinghan.Plane.Frontier.FullFan.six_shared
#print axioms Xinghan.Plane.Frontier.FullFan.spoke_five
#print axioms Xinghan.Plane.Frontier.FullFan.radial_five
#print axioms Xinghan.Plane.Frontier.FullFan.radial_tie
#print axioms Xinghan.Plane.Frontier.Saturated.lace_pairs
#print axioms Xinghan.Plane.Frontier.Saturated.six_balance
#print axioms Xinghan.Plane.Frontier.SixBalance.total_weight
#print axioms Xinghan.Plane.Frontier.SixBalance.opposite_gap
#print axioms Xinghan.Plane.Frontier.SixBalance.pinned
#print axioms Xinghan.Plane.Frontier.SixBalance.split_mass
#print axioms Xinghan.Plane.Frontier.FullFan.pinned_pair
#print axioms Xinghan.Plane.Frontier.FullFan.two_heavier
#print axioms Xinghan.Plane.Frontier.bucket_mem
#print axioms Xinghan.Plane.Frontier.bucket_size_one
#print axioms Xinghan.Plane.Frontier.bucket_singles
#print axioms Xinghan.Plane.Frontier.bucket_total
#print axioms Xinghan.Plane.Frontier.here_nonneg
#print axioms Xinghan.Plane.Frontier.here_pos
#print axioms Xinghan.Plane.Frontier.here_pair
#print axioms Xinghan.Plane.Frontier.bucket_six
#print axioms Xinghan.Plane.Frontier.bucket_max
#print axioms Xinghan.Plane.Frontier.names_even
#print axioms Xinghan.Plane.Frontier.names_odd
#print axioms Xinghan.Plane.Frontier.third_term
#print axioms Xinghan.Plane.Frontier.singles_indicator
#print axioms Xinghan.Plane.Frontier.six_alone_total
#print axioms Xinghan.Plane.Frontier.Saturated.solo_total
#print axioms Xinghan.Plane.Frontier.FullFan.rim_sole
#print axioms Xinghan.Plane.Frontier.FullFan.solo_count
#print axioms Xinghan.Plane.Frontier.Saturated.radial_total
#print axioms Xinghan.Plane.Frontier.FullFan.ten_mass
#print axioms Xinghan.Plane.Frontier.FullFan.radial_ceiling
#print axioms Xinghan.Plane.Frontier.FullFan.more_than_five
#print axioms Xinghan.Plane.Frontier.FullFan.twice_five
#print axioms Xinghan.Plane.Frontier.FullFan.second_pair
#print axioms Xinghan.Plane.Frontier.caught_inside
#print axioms Xinghan.Plane.Frontier.internal_class
#print axioms Xinghan.Plane.Frontier.left_end
#print axioms Xinghan.Plane.Frontier.last_start
#print axioms Xinghan.Plane.Frontier.whole_window
#print axioms Xinghan.Plane.Frontier.inner_move
#print axioms Xinghan.Plane.Frontier.inner_swap_sum
#print axioms Xinghan.Plane.Frontier.one_window
#print axioms Xinghan.Plane.Frontier.window_floor
#print axioms Xinghan.Plane.Frontier.keeper
#print axioms Xinghan.Plane.Frontier.peer_reverse
#print axioms Xinghan.Plane.Frontier.peer_changes
#print axioms Xinghan.Plane.Frontier.window_hall
#print axioms Xinghan.Plane.Frontier.window_bound
#print axioms Xinghan.Plane.Frontier.window_access
#print axioms Xinghan.Plane.Frontier.nine_turns
#print axioms Xinghan.Plane.Frontier.nine_bound
#print axioms Xinghan.Plane.Frontier.nine_forbidden
#print axioms Xinghan.Plane.Frontier.in_selections
#print axioms Xinghan.Plane.Frontier.root_selection
#print axioms Xinghan.Plane.Frontier.batch_price
#print axioms Xinghan.Plane.Frontier.batch_floor
#print axioms Xinghan.Plane.Frontier.BlockOrbit.start
#print axioms Xinghan.Plane.Frontier.batch_orbit
#print axioms Xinghan.Plane.Frontier.orbit_floor
#print axioms Xinghan.Plane.Frontier.flipped_partner
#print axioms Xinghan.Plane.Frontier.mixed_iff
#print axioms Xinghan.Plane.Frontier.all_mixed
#print axioms Xinghan.Plane.Frontier.select_class
#print axioms Xinghan.Plane.Frontier.BlockOrbit.locked
#print axioms Xinghan.Plane.Frontier.rigid_iff
#print axioms Xinghan.Plane.Frontier.packed_orbit
#print axioms Xinghan.Plane.Frontier.missing_after_swap
#print axioms Xinghan.Plane.Frontier.rename_price
#print axioms Xinghan.Plane.Frontier.joint_floor
#print axioms Xinghan.Plane.Frontier.solo_certificate
#print axioms Xinghan.Plane.Frontier.no_records
#print axioms Xinghan.Plane.Frontier.FiveCap.level_constant
#print axioms Xinghan.Plane.Frontier.shift_five_mass
#print axioms Xinghan.Plane.Frontier.FiveCap.level_mass
#print axioms Xinghan.Plane.Frontier.pent_five_sum
#print axioms Xinghan.Plane.Frontier.pent_gap_difference
#print axioms Xinghan.Plane.Frontier.FiveCap.five_gaps
#print axioms Xinghan.Plane.Frontier.FiveCap.gap_test
#print axioms Xinghan.Plane.Frontier.PentBudget.nonneg
#print axioms Xinghan.Plane.Frontier.PentBudget.dominates
#print axioms Xinghan.Plane.Frontier.PentBudget.sum_cap
#print axioms Xinghan.Plane.Frontier.PentBudget.floor
#print axioms Xinghan.Plane.Frontier.PentBudget.adjacent
#print axioms Xinghan.Plane.Frontier.PentBudget.pick
#print axioms Xinghan.Plane.Frontier.point_sum
#print axioms Xinghan.Plane.Frontier.domino_sum
#print axioms Xinghan.Plane.Frontier.domino_cut
#print axioms Xinghan.Plane.Frontier.PentBudget.cut
#print axioms Xinghan.Plane.Frontier.ShortDeck.put
#print axioms Xinghan.Plane.Frontier.PentBudget.short_ind
#print axioms Xinghan.Plane.Frontier.PentBudget.short
#print axioms Xinghan.Plane.Frontier.PentBudget.pack
#print axioms Xinghan.Plane.Frontier.ShortDeck.bounds
#print axioms Xinghan.Plane.Frontier.PentDeck.minimal
#print axioms Xinghan.Plane.Frontier.PentBudget.no_empty
#print axioms Xinghan.Plane.Frontier.common_deck_iff
#print axioms Xinghan.Plane.Frontier.FiveCap.budget
#print axioms Xinghan.Plane.Frontier.FiveCap.decode
#print axioms Xinghan.Plane.Frontier.FiveCap.no_empty_iff
#print axioms Xinghan.Plane.Frontier.FullFan.exit_total
#print axioms Xinghan.Plane.Frontier.FullFan.deck_exit
#print axioms Xinghan.Plane.Frontier.chordCode.iff_pin
#print axioms Xinghan.Plane.Frontier.first_chord
#print axioms Xinghan.Plane.Frontier.middle_chord
#print axioms Xinghan.Plane.Frontier.last_chord
#print axioms Xinghan.Plane.Frontier.mem_chord
#print axioms Xinghan.Plane.Frontier.chord_vote
#print axioms Xinghan.Plane.Frontier.FiveBand.three_votes
#print axioms Xinghan.Plane.Frontier.FiveBand.gap_vote
#print axioms Xinghan.Plane.Frontier.never_both
#print axioms Xinghan.Plane.Frontier.coupled_gaps
#print axioms Xinghan.Plane.Frontier.coupled_floor
#print axioms Xinghan.Plane.Frontier.paint_with_edge
#print axioms Xinghan.Plane.Frontier.ear_rows
#print axioms Xinghan.Plane.Frontier.FiveCap.coupled
#print axioms Xinghan.Plane.Frontier.FiveCap.alternative
#print axioms Xinghan.Plane.Frontier.FiveCap.reverse_surplus
#print axioms Xinghan.Plane.Frontier.none_of_pent_zero
#print axioms Xinghan.Plane.Frontier.FiveBand.neighbour_counts
#print axioms Xinghan.Plane.Frontier.FiveCap.two_levels
#print axioms Xinghan.Plane.Frontier.ear_distinct
#print axioms Xinghan.Plane.Frontier.ear_trade
#print axioms Xinghan.Plane.Frontier.ear_double
#print axioms Xinghan.Plane.Frontier.BlockOrbit.posts
#print axioms Xinghan.Plane.Frontier.BlockOrbit.fenced
#print axioms Xinghan.Plane.Frontier.BlockOrbit.sides
#print axioms Xinghan.Plane.Frontier.sideUndo
#print axioms Xinghan.Plane.Frontier.star_unchanged
#print axioms Xinghan.Plane.Frontier.otherArc.off
#print axioms Xinghan.Plane.Frontier.SealedDisk.move
#print axioms Xinghan.Plane.Frontier.Travel.trans
#print axioms Xinghan.Plane.Frontier.Travel.restrict
#print axioms Xinghan.Plane.Frontier.SealedDisk.travel
#print axioms Xinghan.Plane.Frontier.Travel.rename
#print axioms Xinghan.Plane.Frontier.Travel.weight
#print axioms Xinghan.Plane.Frontier.bothWays.trans
#print axioms Xinghan.Plane.Frontier.bothWays.shrink
#print axioms Xinghan.Plane.Frontier.bothWays.invariant
#print axioms Xinghan.Plane.Frontier.SealedDisk.trip
#print axioms Xinghan.Plane.Frontier.SealedDisk.inside_trip
#print axioms Xinghan.Plane.Frontier.SealedDisk.tint
#print axioms Xinghan.Plane.Frontier.SealedDisk.outside_trip
#print axioms Xinghan.Plane.Frontier.SealedDisk.left_gate
#print axioms Xinghan.Plane.Frontier.SealedDisk.left_between
#print axioms Xinghan.Plane.Frontier.SealedDisk.left_exit
#print axioms Xinghan.Plane.Frontier.SealedDisk.right_gate
#print axioms Xinghan.Plane.Frontier.SealedDisk.right_between
#print axioms Xinghan.Plane.Frontier.SealedDisk.right_exit
#print axioms Xinghan.Plane.Frontier.SealedDisk.left_route
#print axioms Xinghan.Plane.Frontier.SealedDisk.right_route
#print axioms Xinghan.Plane.Frontier.SealedDisk.half_loop
#print axioms Xinghan.Plane.Frontier.SealedDisk.repeated
#print axioms Xinghan.Plane.Frontier.SealedDisk.edge_return
#print axioms Xinghan.Plane.Frontier.SealedDisk.edge_bound
#print axioms Xinghan.Plane.Frontier.SealedDisk.edge_half
#print axioms Xinghan.Plane.Frontier.SealedDisk.twice
#print axioms Xinghan.Plane.Frontier.FiveCap.sealed
#print axioms Xinghan.Plane.Frontier.FiveCap.edge_count
#print axioms Xinghan.Plane.Frontier.free_slot_equal
#print axioms Xinghan.Plane.Frontier.free_slot_four
#print axioms Xinghan.Plane.Frontier.FiveCap.blank_split
#print axioms Xinghan.Plane.Frontier.FiveCap.eight
#print axioms Xinghan.Plane.Frontier.FullFan.eight_multiple
#print axioms Xinghan.Plane.Frontier.star_changed
#print axioms Xinghan.Plane.Frontier.SealedDisk.closed_move
#print axioms Xinghan.Plane.Frontier.Across.trans
#print axioms Xinghan.Plane.Frontier.SealedDisk.paint
#print axioms Xinghan.Plane.Frontier.SealedDisk.across
#print axioms Xinghan.Plane.Frontier.SealedDisk.turn0
#print axioms Xinghan.Plane.Frontier.SealedDisk.turn1
#print axioms Xinghan.Plane.Frontier.SealedDisk.turn2
#print axioms Xinghan.Plane.Frontier.SealedDisk.turn3
#print axioms Xinghan.Plane.Frontier.SealedDisk.turn4
#print axioms Xinghan.Plane.Frontier.spareFlip_moves
#print axioms Xinghan.Plane.Frontier.spareFlip_inverse
#print axioms Xinghan.Plane.Frontier.spareFlip_free
#print axioms Xinghan.Plane.Frontier.SealedDisk.five_exchange
#print axioms Xinghan.Plane.Frontier.spareFlip_avoids
#print axioms Xinghan.Plane.Frontier.spareFlip_natural
#print axioms Xinghan.Plane.Frontier.SealedDisk.exchange_names
#print axioms Xinghan.Plane.Frontier.full_pattern
#print axioms Xinghan.Plane.Frontier.Across.backshift
#print axioms Xinghan.Plane.Frontier.FiveCap.shift_sealed
#print axioms Xinghan.Plane.Frontier.FiveCap.all_exchange
#print axioms Xinghan.Plane.Frontier.FiveCap.exchange_row
#print axioms Xinghan.Plane.Frontier.Across.mask_bound
#print axioms Xinghan.Plane.Frontier.Across.mask_eq
#print axioms Xinghan.Plane.Frontier.FiveCap.sheet_symmetry
#print axioms Xinghan.Plane.Frontier.FullFan.exit_by_sheet
#print axioms Xinghan.Plane.Frontier.sideHue_cover
#print axioms Xinghan.Plane.Frontier.sideHue_inj
#print axioms Xinghan.Plane.Frontier.sideHue_flip
#print axioms Xinghan.Plane.Frontier.sideHue_turn
#print axioms Xinghan.Plane.Frontier.backName_turn
#print axioms Xinghan.Plane.Frontier.orbit_mem
#print axioms Xinghan.Plane.Frontier.FiveViews.near
#print axioms Xinghan.Plane.Frontier.FiveViews.opposite
#print axioms Xinghan.Plane.Frontier.FiveViews.advance
#print axioms Xinghan.Plane.Frontier.FiveViews.two_le
#print axioms Xinghan.Plane.Frontier.FiveViews.same
#print axioms Xinghan.Plane.Frontier.FiveViews.record
#print axioms Xinghan.Plane.Frontier.label_unique
#print axioms Xinghan.Plane.Frontier.FiveViews.extend
#print axioms Xinghan.Plane.Frontier.FiveViews.witness
#print axioms Xinghan.Plane.Frontier.orbit_at
#print axioms Xinghan.Plane.Frontier.allViews.can_tell
#print axioms Xinghan.Plane.Frontier.allViews.short_pair
#print axioms Xinghan.Plane.Frontier.allViews.long_pair
#print axioms Xinghan.Plane.Frontier.table5
#print axioms Xinghan.Plane.Frontier.look_short
#print axioms Xinghan.Plane.Frontier.look_long
#print axioms Xinghan.Plane.Frontier.FiveViews.mass
#print axioms Xinghan.Plane.Frontier.FiveViews.mass_symm
#print axioms Xinghan.Plane.Frontier.FiveViews.by_label
#print axioms Xinghan.Plane.Frontier.FiveViews.total
#print axioms Xinghan.Plane.Frontier.count_from
#print axioms Xinghan.Plane.Frontier.FiveViews.fixed_label
#print axioms Xinghan.Plane.Frontier.FiveViews.pair_sum
#print axioms Xinghan.Plane.Frontier.FiveViews.short
#print axioms Xinghan.Plane.Frontier.sum_opposite
#print axioms Xinghan.Plane.Frontier.FiveViews.long
#print axioms Xinghan.Plane.Frontier.outerMetric_sym
#print axioms Xinghan.Plane.Frontier.bitDistance_sym
#print axioms Xinghan.Plane.Frontier.FiveViews.near_metric
#print axioms Xinghan.Plane.Frontier.FiveViews.far_metric
#print axioms Xinghan.Plane.Frontier.FiveViews.metric
#print axioms Xinghan.Plane.Frontier.bit_total
#print axioms Xinghan.Plane.Frontier.bit_cross
#print axioms Xinghan.Plane.Frontier.bit_square
#print axioms Xinghan.Plane.Frontier.three_sum5
#print axioms Xinghan.Plane.Frontier.FiveViews.form
#print axioms Xinghan.Plane.Frontier.FiveViews.hypermetric
#print axioms Xinghan.Plane.Frontier.FiveCap.views
#print axioms Xinghan.Plane.Frontier.FullFan.closed_views
#print axioms Xinghan.Plane.Frontier.FullFan.exit_by_form
#print axioms Xinghan.Plane.Frontier.bit_triangle
#print axioms Xinghan.Plane.Frontier.bitDistance_triangle
#print axioms Xinghan.Plane.Frontier.FiveViews.three
#print axioms Xinghan.Plane.Frontier.FiveViews.bounded
#print axioms Xinghan.Plane.Frontier.FiveViews.long_max
#print axioms Xinghan.Plane.Frontier.FiveViews.long_if_near_zero
#print axioms Xinghan.Plane.Frontier.bit_limit
#print axioms Xinghan.Plane.Frontier.FiveViews.sum_bound
#print axioms Xinghan.Plane.Frontier.name_five_iff
#print axioms Xinghan.Plane.Frontier.count_five_names
#print axioms Xinghan.Plane.Frontier.five_rename
#print axioms Xinghan.Plane.Frontier.five_scale
#print axioms Xinghan.Plane.Frontier.SealedDisk.identified
#print axioms Xinghan.Plane.Frontier.middle_bits
#print axioms Xinghan.Plane.Frontier.FiveViews.tag_weight
#print axioms Xinghan.Plane.Frontier.nest_two_names
#print axioms Xinghan.Plane.Frontier.Saturated.tag_nest
#print axioms Xinghan.Plane.Frontier.FullFan.nest_only
#print axioms Xinghan.Plane.Frontier.FullFan.spot_only
#print axioms Xinghan.Plane.Frontier.tags_pass
#print axioms Xinghan.Plane.Frontier.avoids.flip
#print axioms Xinghan.Plane.Frontier.FullFan.two_tags_match
#print axioms Xinghan.Plane.Frontier.FullFan.nested_measure
#print axioms Xinghan.Plane.Frontier.make_six
#print axioms Xinghan.Plane.Frontier.ExtraAt.six_fan
#print axioms Xinghan.Plane.Frontier.FullFan.joint_views
#print axioms Xinghan.Plane.Frontier.ExtraAt.weight
#print axioms Xinghan.Plane.Frontier.FullFan.spot_total
#print axioms Xinghan.Plane.Frontier.ExtraAt.split_mass
#print axioms Xinghan.Plane.Frontier.FullFan.orbit_dvd
#print axioms Xinghan.Plane.Frontier.double_mass
#print axioms Xinghan.Plane.Frontier.FullFan.view_scale
#print axioms Xinghan.Plane.Frontier.FullFan.gap_scale
#print axioms Xinghan.Plane.Frontier.FullFan.six_gap
#print axioms Xinghan.Plane.Frontier.tripleBit_pair
#print axioms Xinghan.Plane.Frontier.tripleBit_same
#print axioms Xinghan.Plane.Frontier.FullFan.gap_parity
#print axioms Xinghan.Plane.Frontier.FullFan.gap_loop
#print axioms Xinghan.Plane.Frontier.FullFan.six_floor
#print axioms Xinghan.Plane.Frontier.FullFan.gap_range
#print axioms Xinghan.Plane.Frontier.FullFan.gap_level
#print axioms Xinghan.Plane.Frontier.FullFan.two_sixes
#print axioms Xinghan.Plane.Frontier.FullFan.four_sixes
#print axioms Xinghan.Plane.Frontier.FiveViews.twin
#print axioms Xinghan.Plane.Frontier.FiveViews.twin_balance
#print axioms Xinghan.Plane.Frontier.FullFan.twin_blank
#print axioms Xinghan.Plane.Frontier.FullFan.twin_size
#print axioms Xinghan.Plane.Frontier.FullFan.twin_one
#print axioms Xinghan.Plane.Frontier.FullFan.twin_locked
#print axioms Xinghan.Plane.Frontier.FullFan.present
#print axioms Xinghan.Plane.Frontier.FullFan.recognise
#print axioms Xinghan.Plane.Frontier.link_blank
#print axioms Xinghan.Plane.Frontier.FullFan.twin_link
#print axioms Xinghan.Plane.Frontier.FullFan.touch_boundary
#print axioms Xinghan.Plane.Frontier.edgeEnds_insert
#print axioms Xinghan.Plane.Frontier.FullFan.edge_cap
#print axioms Xinghan.Plane.Frontier.edgeEnds_grow
#print axioms Xinghan.Plane.Frontier.pair_bound_by
#print axioms Xinghan.Plane.Frontier.tax_sites
#print axioms Xinghan.Plane.Frontier.tax_links
#print axioms Xinghan.Plane.Frontier.six_marks
#print axioms Xinghan.Plane.Frontier.six_links
#print axioms Xinghan.Plane.Frontier.pair_mix
#print axioms Xinghan.Plane.Frontier.off_pair
#print axioms Xinghan.Plane.Frontier.FullFan.seven_short
#print axioms Xinghan.Plane.Frontier.FullFan.rim_uses
#print axioms Xinghan.Plane.Frontier.FullFan.two_unique
#print axioms Xinghan.Plane.Frontier.FullFan.near_link
#print axioms Xinghan.Plane.Frontier.FullFan.root_step
#print axioms Xinghan.Plane.Frontier.FullFan.one_root
#print axioms Xinghan.Plane.Frontier.FullFan.first_two
#print axioms Xinghan.Plane.Frontier.FullFan.six_obstruction
#print axioms Xinghan.Plane.Frontier.SealedDisk.preserve_two
#print axioms Xinghan.Plane.Frontier.noFloat.meets
#print axioms Xinghan.Plane.Frontier.FullFan.some_step
#print axioms Xinghan.Plane.Frontier.FullFan.float_choice
#print axioms Xinghan.Plane.Frontier.FullFan.away
#print axioms Xinghan.Plane.Frontier.FullFan.detect
#print axioms Xinghan.Plane.Frontier.FullFan.paired_watch
#print axioms Xinghan.Plane.Frontier.FullFan.forbid_readers
#print axioms Xinghan.Plane.Frontier.FullFan.read_at_six
#print axioms Xinghan.Plane.Frontier.FullFan.separated_sixes
#print axioms Xinghan.Plane.Frontier.no_three_core
#print axioms Xinghan.Plane.Frontier.few_edges
#print axioms Xinghan.Plane.Frontier.no_three_planar
#print axioms Xinghan.Plane.Frontier.cross_simple
#print axioms Xinghan.Plane.Frontier.cross_no_three
#print axioms Xinghan.Plane.Frontier.FullFan.cross_three
#print axioms Xinghan.Plane.Frontier.FullFan.cross_bound
#print axioms Xinghan.Plane.Frontier.four_marks
#print axioms Xinghan.Plane.Frontier.four_links
#print axioms Xinghan.Plane.Frontier.cross_ends
#print axioms Xinghan.Plane.Frontier.cross_mix
#print axioms Xinghan.Plane.Frontier.FullFan.cross_choice
#print axioms Xinghan.Plane.Frontier.FullFan.first_readers
#print axioms Xinghan.Plane.Frontier.FullFan.neighbour_sixes
#print axioms Xinghan.Plane.Frontier.FullFan.any_two_sixes
#print axioms Xinghan.Plane.Frontier.FullFan.free_site
#print axioms Xinghan.Plane.Frontier.FullFan.avoid_first
#print axioms Xinghan.Plane.Frontier.joint_shift
#print axioms Xinghan.Plane.Frontier.oneAway.shift
#print axioms Xinghan.Plane.Frontier.oneAway.rename
#print axioms Xinghan.Plane.Frontier.step_bit
#print axioms Xinghan.Plane.Frontier.FiveViews.step_bits
#print axioms Xinghan.Plane.Frontier.FullFan.nearby_except
#print axioms Xinghan.Plane.Frontier.FullFan.single_label
#print axioms Xinghan.Plane.Frontier.FullFan.single_same
#print axioms Xinghan.Plane.Frontier.changeBit_opp
#print axioms Xinghan.Plane.Frontier.changeBit_only
#print axioms Xinghan.Plane.Frontier.FullFan.one_step_bit
#print axioms Xinghan.Plane.Frontier.FullFan.directions
#print axioms Xinghan.Plane.Frontier.FullFan.even_labels
#print axioms Xinghan.Plane.Frontier.evenRead.half
#print axioms Xinghan.Plane.Frontier.apart_change
#print axioms Xinghan.Plane.Frontier.change_index
#print axioms Xinghan.Plane.Frontier.double_other
#print axioms Xinghan.Plane.Frontier.double_start
#print axioms Xinghan.Plane.Frontier.evenRead.three
#print axioms Xinghan.Plane.Frontier.evenRead.four
#print axioms Xinghan.Plane.Frontier.twoDirections.large
#print axioms Xinghan.Plane.Frontier.evenRead.tiny
#print axioms Xinghan.Plane.Frontier.FiveViews.large_side
#print axioms Xinghan.Plane.Frontier.FullFan.forty
#print axioms Xinghan.Plane.Frontier.three_closed
#print axioms Xinghan.Plane.Frontier.MaximalNet.no_three_friends
#print axioms Xinghan.Plane.Frontier.MaximalNet.no_four
#print axioms Xinghan.Plane.Frontier.corner_repeat
#print axioms Xinghan.Plane.Frontier.corner_step
#print axioms Xinghan.Plane.Frontier.MaximalNet.node_back
#print axioms Xinghan.Plane.Frontier.MaximalNet.node_three
#print axioms Xinghan.Plane.Frontier.line_cycle
#print axioms Xinghan.Plane.Frontier.node_sum
#print axioms Xinghan.Plane.Frontier.count_line
#print axioms Xinghan.Plane.Frontier.MaximalNet.cancel_faces
#print axioms Xinghan.Plane.Frontier.MaximalNet.cancel_outside
#print axioms Xinghan.Plane.Frontier.five_mod_four
#print axioms Xinghan.Plane.Frontier.label_count
#print axioms Xinghan.Plane.Frontier.FullFan.odd_line
#print axioms Xinghan.Plane.Frontier.tickSeat_prev
#print axioms Xinghan.Plane.Frontier.FullFan.ban_stamps
#print axioms Xinghan.Plane.Frontier.tick_lookup
#print axioms Xinghan.Plane.Frontier.ticks_are_spaced
#print axioms Xinghan.Plane.Frontier.tick_missing
#print axioms Xinghan.Plane.Frontier.tight_pair
#print axioms Xinghan.Plane.Frontier.FullFan.no_ten_loop
#print axioms Xinghan.Plane.Frontier.tick_step
#print axioms Xinghan.Plane.Frontier.beat_step
#print axioms Xinghan.Plane.Frontier.FiveViews.pass_tick
#print axioms Xinghan.Plane.Frontier.tick_succ
#print axioms Xinghan.Plane.Frontier.FiveViews.run_start
#print axioms Xinghan.Plane.Frontier.pulse_end
#print axioms Xinghan.Plane.Frontier.FullFan.no_return_two
#print axioms Xinghan.Plane.Frontier.FullFan.two_witnesses
#print axioms Xinghan.Plane.Frontier.FullFan.reset_label
#print axioms Xinghan.Plane.Frontier.FullFan.no_unique_label
#print axioms Xinghan.Plane.Frontier.FullFan.at_least_twice
#print axioms Xinghan.Plane.Frontier.loop_ten
#print axioms Xinghan.Plane.Frontier.tick_translate
#print axioms Xinghan.Plane.Frontier.FullFan.no_ten_offset
#print axioms Xinghan.Plane.Frontier.FiveViews.beat_mass
#print axioms Xinghan.Plane.Frontier.FullFan.two_rows
#print axioms Xinghan.Plane.Frontier.two_cover
#print axioms Xinghan.Plane.Frontier.reset_implies
#print axioms Xinghan.Plane.Frontier.sameAway.same_two
#print axioms Xinghan.Plane.Frontier.FullFan.column
#print axioms Xinghan.Plane.Frontier.FullFan.twenty
#print axioms Xinghan.Plane.Frontier.FullFan.guard_site
#print axioms Xinghan.Plane.Frontier.guarded.shift
#print axioms Xinghan.Plane.Frontier.guarded.rename
#print axioms Xinghan.Plane.Frontier.FullFan.guard_pair
#print axioms Xinghan.Plane.Frontier.FiveViews.closed_beat
#print axioms Xinghan.Plane.Frontier.FiveViews.unchanged
#print axioms Xinghan.Plane.Frontier.agree_move
#print axioms Xinghan.Plane.Frontier.FullFan.guarded_step
#print axioms Xinghan.Plane.Frontier.FullFan.force_move
#print axioms Xinghan.Plane.Frontier.dialRun.follows
#print axioms Xinghan.Plane.Frontier.FullFan.guard_fixed
#print axioms Xinghan.Plane.Frontier.FullFan.rests_one
#print axioms Xinghan.Plane.Frontier.FullFan.rests_alternate
#print axioms Xinghan.Plane.Frontier.FullFan.same_sides
#print axioms Xinghan.Plane.Frontier.vertex_at
#print axioms Xinghan.Plane.Frontier.one_of_three
#print axioms Xinghan.Plane.Frontier.joint_protect
#print axioms Xinghan.Plane.Frontier.one_near
#print axioms Xinghan.Plane.Frontier.ExtraAt.agree_if_sides
#print axioms Xinghan.Plane.Frontier.ExtraAt.same_marks
#print axioms Xinghan.Plane.Frontier.dialRun.three_marks
#print axioms Xinghan.Plane.Frontier.ExtraAt.ten_fixed
#print axioms Xinghan.Plane.Frontier.dialRun.ten_rim
#print axioms Xinghan.Plane.Frontier.FullFan.low_fixed
#print axioms Xinghan.Plane.Frontier.FullFan.five_opposite
#print axioms Xinghan.Plane.Frontier.nonrest_index
#print axioms Xinghan.Plane.Frontier.FullFan.changes_at
#print axioms Xinghan.Plane.Frontier.FullFan.difference_site
#print axioms Xinghan.Plane.Frontier.FullFan.deep_only
#print axioms Xinghan.Plane.Frontier.richWord.nonneg
#print axioms Xinghan.Plane.Frontier.richWord.cell
#print axioms Xinghan.Plane.Frontier.richWord.share
#print axioms Xinghan.Plane.Frontier.FullFan.cell_balance
#print axioms Xinghan.Plane.Frontier.FullFan.two_signs
#print axioms Xinghan.Plane.Frontier.three_suffice
#print axioms Xinghan.Plane.Frontier.FullFan.sign_cut
#print axioms Xinghan.Plane.Frontier.FullFan.no_short_cut
#print axioms Xinghan.Plane.Frontier.FullFan.under_sixty
#print axioms Xinghan.Plane.Frontier.FullFan.short_change
#print axioms Xinghan.Plane.Frontier.shield_two
#print axioms Xinghan.Plane.Frontier.FiveViews.positive
#print axioms Xinghan.Plane.Frontier.FullFan.keep_outer
#print axioms Xinghan.Plane.Frontier.FullFan.short_outer
#print axioms Xinghan.Plane.Frontier.FullFan.screen
#print axioms Xinghan.Plane.Frontier.FullFan.joint_anchor
#print axioms Xinghan.Plane.Frontier.outChange_back
#print axioms Xinghan.Plane.Frontier.outChange_fixed
#print axioms Xinghan.Plane.Frontier.only02.apply
#print axioms Xinghan.Plane.Frontier.only02.proper
#print axioms Xinghan.Plane.Frontier.switch_twice
#print axioms Xinghan.Plane.Frontier.side_two
#print axioms Xinghan.Plane.Frontier.outChange_rim
#print axioms Xinghan.Plane.Frontier.FullFan.outChange_read
#print axioms Xinghan.Plane.Frontier.FullFan.out_le
#print axioms Xinghan.Plane.Frontier.FullFan.outer_equal
#print axioms Xinghan.Plane.Frontier.FullFan.outer_sixty
#print axioms Xinghan.Plane.Frontier.SealedDisk.actual_move
#print axioms Xinghan.Plane.Frontier.clockChange_inj
#print axioms Xinghan.Plane.Frontier.FiveViews.clock_step
#print axioms Xinghan.Plane.Frontier.mem_clock
#print axioms Xinghan.Plane.Frontier.FullFan.clock_size
#print axioms Xinghan.Plane.Frontier.FullFan.clock_map
#print axioms Xinghan.Plane.Frontier.FullFan.map_inj
#print axioms Xinghan.Plane.Frontier.FullFan.in_book
#print axioms Xinghan.Plane.Frontier.FullFan.book_inj
#print axioms Xinghan.Plane.Frontier.FullFan.three_track
#print axioms Xinghan.Plane.Frontier.ThreeTrack.run
#print axioms Xinghan.Plane.Frontier.ThreeTrack.tracks
#print axioms Xinghan.Plane.Frontier.fixedHue.symm
#print axioms Xinghan.Plane.Frontier.fixedHue.trans
#print axioms Xinghan.Plane.Frontier.three_round
#print axioms Xinghan.Plane.Frontier.ThreeTrack.identify
#print axioms Xinghan.Plane.Frontier.ThreeTrack.sync
#print axioms Xinghan.Plane.Frontier.ThreeTrack.identify_last
#print axioms Xinghan.Plane.Frontier.ThreeTrack.row
#print axioms Xinghan.Plane.Frontier.ThreeTrack.blank
#print axioms Xinghan.Plane.Frontier.FullFan.pair_site
#print axioms Xinghan.Plane.Frontier.changedPair.shift
#print axioms Xinghan.Plane.Frontier.changedPair.rename
#print axioms Xinghan.Plane.Frontier.FiveViews.pair_in
#print axioms Xinghan.Plane.Frontier.ThreeTrack.find_mate
#print axioms Xinghan.Plane.Frontier.ThreeTrack.cross
#print axioms Xinghan.Plane.Frontier.sameInk.refl
#print axioms Xinghan.Plane.Frontier.sameInk.symm
#print axioms Xinghan.Plane.Frontier.sameInk.trans
#print axioms Xinghan.Plane.Frontier.footprint.diff
#print axioms Xinghan.Plane.Frontier.four_plain
#print axioms Xinghan.Plane.Frontier.ink_clash
#print axioms Xinghan.Plane.Frontier.ink_zero
#print axioms Xinghan.Plane.Frontier.MaximalNet.triangle_away
#print axioms Xinghan.Plane.Frontier.other_three
#print axioms Xinghan.Plane.Frontier.third_track
#print axioms Xinghan.Plane.Frontier.ThreeTrack.both
#print axioms Xinghan.Plane.Frontier.ThreeTrack.triangle
#print axioms Xinghan.Plane.Frontier.ThreeTrack.pair_repeat
#print axioms Xinghan.Plane.Frontier.ThreeTrack.repeat_next
#print axioms Xinghan.Plane.Frontier.allInk.from_two
#print axioms Xinghan.Plane.Frontier.allInk.mates
#print axioms Xinghan.Plane.Frontier.allInk.around
#print axioms Xinghan.Plane.Frontier.ThreeTrack.forward
#print axioms Xinghan.Plane.Frontier.ThreeTrack.dichotomy
#print axioms Xinghan.Plane.Frontier.ThreeTrack.two_fixed
#print axioms Xinghan.Plane.Frontier.sum_a
#print axioms Xinghan.Plane.Frontier.sum_b
#print axioms Xinghan.Plane.Frontier.sum_c
#print axioms Xinghan.Plane.Frontier.sum_three
#print axioms Xinghan.Plane.Frontier.steady_by_two
#print axioms Xinghan.Plane.Frontier.sum_snd
#print axioms Xinghan.Plane.Frontier.sum_flip
#print axioms Xinghan.Plane.Frontier.inkSum_ne
#print axioms Xinghan.Plane.Frontier.clock_closed_sum
#print axioms Xinghan.Plane.Frontier.ThreeTrack.fourth
#print axioms Xinghan.Plane.Frontier.FullFan.no_three_rows
#print axioms Xinghan.Plane.Frontier.richWord.one
#print axioms Xinghan.Plane.Frontier.FullFan.small_mass
#print axioms Xinghan.Plane.Frontier.FullFan.small_cell
#print axioms Xinghan.Plane.Frontier.FullFan.forty_or_sixty
#print axioms Xinghan.Plane.Frontier.wideEnough.add
#print axioms Xinghan.Plane.Frontier.wideWord.rotate
#print axioms Xinghan.Plane.Frontier.wideWord.two_heads
#print axioms Xinghan.Plane.Frontier.wideWord.zero
#print axioms Xinghan.Plane.Frontier.wideWord.one
#print axioms Xinghan.Plane.Frontier.EarTest.wide
#print axioms Xinghan.Plane.Frontier.wideWord.all
#print axioms Xinghan.Plane.Frontier.four_pass
#print axioms Xinghan.Plane.Frontier.fanClose.legal
#print axioms Xinghan.Plane.Frontier.fanClose.avoid
#print axioms Xinghan.Plane.Frontier.newInterval.forces
#print axioms Xinghan.Plane.Frontier.four_fails_expansion
#print axioms Xinghan.Plane.Frontier.fanClose.of_avoid
#print axioms Xinghan.Plane.Frontier.cleanLoop.replace
#print axioms Xinghan.Plane.Frontier.fan_close_iff
#print axioms Xinghan.Plane.Frontier.ring_clean
#print axioms Xinghan.Plane.Frontier.FullFan.words_clean
#print axioms Xinghan.Plane.Frontier.FullFan.ink_iff
#print axioms Xinghan.Plane.Frontier.FullFan.one_fan_test
#print axioms Xinghan.Plane.Frontier.FullFan.post_test
#print axioms Xinghan.Plane.Frontier.all_lengths_fail
#print axioms Xinghan.Plane.Frontier.fourWords.one_spot
#print axioms Xinghan.Plane.Frontier.five_list
#print axioms Xinghan.Plane.Frontier.proper_list
#print axioms Xinghan.Plane.Frontier.FullFan.full_words
#print axioms Xinghan.Plane.Frontier.FullFan.tests_before
#print axioms Xinghan.Plane.Frontier.FullFan.tests_after
#print axioms Xinghan.Plane.Frontier.exact_table_iff
#print axioms Xinghan.Plane.Frontier.real_plane_of_exact
#print axioms Xinghan.Plane.Frontier.combines.one
#print axioms Xinghan.Plane.Frontier.combines.all
#print axioms Xinghan.Plane.Frontier.combines.read
#print axioms Xinghan.Plane.Frontier.combines.cut
#print axioms Xinghan.Plane.Frontier.combines.cross
#print axioms Xinghan.Plane.Frontier.choosesInk.meet
#print axioms Xinghan.Plane.Frontier.inkPositions.iff
#print axioms Xinghan.Plane.Frontier.combines.positions
#print axioms Xinghan.Plane.Frontier.choosesInk.follows
#print axioms Xinghan.Plane.Frontier.choosesInk.inter
#print axioms Xinghan.Plane.Frontier.combines.project
#print axioms Xinghan.Plane.Frontier.power_word_iff
#print axioms Xinghan.Plane.Frontier.power_map_iff
#print axioms Xinghan.Plane.Frontier.allApart.simple
#print axioms Xinghan.Plane.Frontier.ringTags.good
#print axioms Xinghan.Plane.Frontier.ringTags.hit
#print axioms Xinghan.Plane.Frontier.ringTags.mark
#print axioms Xinghan.Plane.Frontier.ringTags.inj
#print axioms Xinghan.Plane.Frontier.ringTags.exact
#print axioms Xinghan.Plane.Frontier.bars3.clean
#print axioms Xinghan.Plane.Frontier.bars3.view
#print axioms Xinghan.Plane.Frontier.no_power_plane
#print axioms Xinghan.Plane.Frontier.pins_locate
#print axioms Xinghan.Plane.Frontier.power_pins_unique
#print axioms Xinghan.Plane.Frontier.pinLift.replicate
#print axioms Xinghan.Plane.Frontier.pinLift.iff
#print axioms Xinghan.Plane.Frontier.FullFan.to_power
#print axioms Xinghan.Plane.Frontier.FullFan.simulation
#print axioms Xinghan.Plane.Frontier.cutTurn.skew
#print axioms Xinghan.Plane.Frontier.cutTurn.triangle
#print axioms Xinghan.Plane.Frontier.cutFlow.skew
#print axioms Xinghan.Plane.Frontier.cutFlow.face
#print axioms Xinghan.Plane.Frontier.cut_values
#print axioms Xinghan.Plane.Frontier.cut_on_rim
#print axioms Xinghan.Plane.Frontier.FullFan.square_turn
#print axioms Xinghan.Plane.Frontier.fourSteps.split
#print axioms Xinghan.Plane.Frontier.steps_opposed
#print axioms Xinghan.Plane.Frontier.triField.flip
#print axioms Xinghan.Plane.Frontier.basedBit.flip
#print axioms Xinghan.Plane.Frontier.basedBit.rim
#print axioms Xinghan.Plane.Frontier.fiveSigns.rim
#print axioms Xinghan.Plane.Frontier.FullFan.pairBarrier
#print axioms Xinghan.Plane.Frontier.consecutiveBits.opposite
#print axioms Xinghan.Plane.Frontier.PairBarrier.five_alternate
#print axioms Xinghan.Plane.Frontier.FullFan.five_alternate
#print axioms Xinghan.Plane.Frontier.FullFan.no_five_bits
#print axioms Xinghan.Plane.Frontier.tick_short
#print axioms Xinghan.Plane.Frontier.first_on_rim
#print axioms Xinghan.Plane.Frontier.two_pulses
#print axioms Xinghan.Plane.Frontier.dialRun.firstSigns
#print axioms Xinghan.Plane.Frontier.dialRun.firstPairs
#print axioms Xinghan.Plane.Frontier.FullFan.edge_three_times
#print axioms Xinghan.Plane.Frontier.DiskSum.of_faces
#print axioms Xinghan.Plane.Frontier.DiskSum.pairBarrier
#print axioms Xinghan.Plane.Frontier.DiskSum.five_alternate
#print axioms Xinghan.Plane.Frontier.weakTen.rim
#print axioms Xinghan.Plane.Frontier.weakTen.proper
#print axioms Xinghan.Plane.Frontier.decode.law
#print axioms Xinghan.Plane.Frontier.DiskSum.no_ten_loop
#print axioms Xinghan.Plane.Frontier.DiskSum.has_snag
#print axioms Xinghan.Plane.Frontier.FullFan.has_snag
#print axioms Xinghan.Plane.Frontier.weakTen.outside
#print axioms Xinghan.Plane.Frontier.weakTen.spread
#print axioms Xinghan.Plane.Frontier.correctedBit.changed
#print axioms Xinghan.Plane.Frontier.corrected.pulse
#print axioms Xinghan.Plane.Frontier.corrected.agrees
#print axioms Xinghan.Plane.Frontier.weakTen.fixed_rim
#print axioms Xinghan.Plane.Frontier.weakTen.fixed_proper
#print axioms Xinghan.Plane.Frontier.DiskSum.local_choice
#print axioms Xinghan.Plane.Frontier.even_tick
#print axioms Xinghan.Plane.Frontier.fixedHue.transfer
#print axioms Xinghan.Plane.Frontier.fixedHue.reverse
#print axioms Xinghan.Plane.Frontier.FullFan.twin_sides
#print axioms Xinghan.Plane.Frontier.one_side
#print axioms Xinghan.Plane.Frontier.FiveViews.side_rigid
#print axioms Xinghan.Plane.Frontier.FullFan.twin_read
#print axioms Xinghan.Plane.Frontier.corrected.keeps
#print axioms Xinghan.Plane.Frontier.FullFan.four_or_near
#print axioms Xinghan.Plane.Frontier.FullFan.snag_size
#print axioms Xinghan.Plane.Frontier.FullFan.weak_sixty
#print axioms Xinghan.Plane.Frontier.solo.here
#print axioms Xinghan.Plane.Frontier.forkAt.left
#print axioms Xinghan.Plane.Frontier.forkAt.right
#print axioms Xinghan.Plane.Frontier.solo.where_marked
#print axioms Xinghan.Plane.Frontier.spacedMarks.two
#print axioms Xinghan.Plane.Frontier.spacedMarks.pair
#print axioms Xinghan.Plane.Frontier.spacedMarks.centre
#print axioms Xinghan.Plane.Frontier.faceMarks.roll
#print axioms Xinghan.Plane.Frontier.separateMarks.swap
#print axioms Xinghan.Plane.Frontier.faceMarks.flip
#print axioms Xinghan.Plane.Frontier.meetsSlot.lit
#print axioms Xinghan.Plane.Frontier.dark_miss
#print axioms Xinghan.Plane.Frontier.solo.miss
#print axioms Xinghan.Plane.Frontier.forkAt.miss
#print axioms Xinghan.Plane.Frontier.faceMarks.two
#print axioms Xinghan.Plane.Frontier.faceMarks.no_run
#print axioms Xinghan.Plane.Frontier.seatTurn.skew
#print axioms Xinghan.Plane.Frontier.seatTurn.unit
#print axioms Xinghan.Plane.Frontier.faceMarks.small
#print axioms Xinghan.Plane.Frontier.faceMarks.nonpos
#print axioms Xinghan.Plane.Frontier.faceMarks.turn
#print axioms Xinghan.Plane.Frontier.forkAt.off
#print axioms Xinghan.Plane.Frontier.solo.root
#print axioms Xinghan.Plane.Frontier.forkAt.root
#print axioms Xinghan.Plane.Frontier.faceMarks.one_fork
#print axioms Xinghan.Plane.Frontier.faceMarks.mixed
#print axioms Xinghan.Plane.Frontier.separateMarks.both
#print axioms Xinghan.Plane.Frontier.seatTurn.shift
#print axioms Xinghan.Plane.Frontier.seatTurn.two_long
#print axioms Xinghan.Plane.Frontier.seatTurn.mixed
#print axioms Xinghan.Plane.Frontier.faceMarks.root_turn
#print axioms Xinghan.Plane.Frontier.RimMarks.pivots
#print axioms Xinghan.Plane.Frontier.seatFlow.skew
#print axioms Xinghan.Plane.Frontier.RimMarks.rim_flow
#print axioms Xinghan.Plane.Frontier.RimMarks.dark_face
#print axioms Xinghan.Plane.Frontier.RimMarks.zero
#print axioms Xinghan.Plane.Frontier.RimMarks.unlocked
#print axioms Xinghan.Plane.Frontier.DiskSum.locked
#print axioms Xinghan.Plane.Frontier.FullFan.locked
#print axioms Xinghan.Plane.Frontier.locked.complete
#print axioms Xinghan.Plane.Frontier.halfHour.of_val
#print axioms Xinghan.Plane.Frontier.halfHour.succ
#print axioms Xinghan.Plane.Frontier.EvenTape.spaced
#print axioms Xinghan.Plane.Frontier.EvenTape.odd
#print axioms Xinghan.Plane.Frontier.EvenTape.missing
#print axioms Xinghan.Plane.Frontier.EvenTape.separate
#print axioms Xinghan.Plane.Frontier.EvenTape.marks
#print axioms Xinghan.Plane.Frontier.EvenTape.apart
#print axioms Xinghan.Plane.Frontier.EvenTape.centre_zero
#print axioms Xinghan.Plane.Frontier.EvenTape.fork_sides
#print axioms Xinghan.Plane.Frontier.EvenTape.rotor
#print axioms Xinghan.Plane.Frontier.DiskSum.rotor
#print axioms Xinghan.Plane.Frontier.FullFan.rotor
#print axioms Xinghan.Plane.Frontier.doubled_hour
#print axioms Xinghan.Plane.Frontier.folded_hour
#print axioms Xinghan.Plane.Frontier.dialRun.even_tape
#print axioms Xinghan.Plane.Frontier.FullFan.even_start
#print axioms Xinghan.Plane.Frontier.FullFan.fork_cycle
#print axioms Xinghan.Plane.Frontier.rotorAt.odd_change
#print axioms Xinghan.Plane.Frontier.rotorAt.odd_ten
#print axioms Xinghan.Plane.Frontier.EvenTape.next_to
#print axioms Xinghan.Plane.Frontier.forkAt.only_slot
#print axioms Xinghan.Plane.Frontier.EvenTape.five_neighbours
#print axioms Xinghan.Plane.Frontier.EvenTape.neighbours_move
#print axioms Xinghan.Plane.Frontier.hitsAgain.ne
#print axioms Xinghan.Plane.Frontier.hitsAgain.shift_ne
#print axioms Xinghan.Plane.Frontier.dialRun.fork_interior
#print axioms Xinghan.Plane.Frontier.FullFan.moving_star
#print axioms Xinghan.Plane.Frontier.FullFan.deep_star
#print axioms Xinghan.Plane.Frontier.Decade.spaced
#print axioms Xinghan.Plane.Frontier.Decade.odd
#print axioms Xinghan.Plane.Frontier.Decade.missing
#print axioms Xinghan.Plane.Frontier.Decade.separate
#print axioms Xinghan.Plane.Frontier.Decade.marks
#print axioms Xinghan.Plane.Frontier.Decade.apart
#print axioms Xinghan.Plane.Frontier.Decade.centre_zero
#print axioms Xinghan.Plane.Frontier.Decade.fork_sides
#print axioms Xinghan.Plane.Frontier.Decade.alternates
#print axioms Xinghan.Plane.Frontier.Decade.odd_ends
#print axioms Xinghan.Plane.Frontier.Decade.bridge
#print axioms Xinghan.Plane.Frontier.Decade.drift
#print axioms Xinghan.Plane.Frontier.DiskSum.drift
#print axioms Xinghan.Plane.Frontier.endSwitch.different
#print axioms Xinghan.Plane.Frontier.DiskSum.no_two
#print axioms Xinghan.Plane.Frontier.ten_read
#print axioms Xinghan.Plane.Frontier.dialRun.decade
#print axioms Xinghan.Plane.Frontier.FullFan.one_return
#print axioms Xinghan.Plane.Frontier.EvenTape.region
#print axioms Xinghan.Plane.Frontier.EvenTape.lag
#print axioms Xinghan.Plane.Frontier.EvenTape.lead
#print axioms Xinghan.Plane.Frontier.EvenTape.trade
#print axioms Xinghan.Plane.Frontier.EvenTape.join_three
#print axioms Xinghan.Plane.Frontier.EvenTape.three_sites
#print axioms Xinghan.Plane.Frontier.FullFan.rest_tape
#print axioms Xinghan.Plane.Frontier.FullFan.rest_moves_zero
#print axioms Xinghan.Plane.Frontier.FullFan.rest_moves_three
#print axioms Xinghan.Plane.Frontier.paint_other
#print axioms Xinghan.Plane.Frontier.paint_changes
#print axioms Xinghan.Plane.Frontier.FullFan.free_uses_other
#print axioms Xinghan.Plane.Frontier.FullFan.rest_anchored
#print axioms Xinghan.Plane.Frontier.fixedHue.band
#print axioms Xinghan.Plane.Frontier.FullFan.move_sides
#print axioms Xinghan.Plane.Frontier.FullFan.move_band
#print axioms Xinghan.Plane.Frontier.FullFan.move_connected
#print axioms Xinghan.Plane.Frontier.FullFan.move_single
#print axioms Xinghan.Plane.Frontier.two_reversed
#print axioms Xinghan.Plane.Frontier.only_pair_trade
#print axioms Xinghan.Plane.Frontier.FullFan.free_exact
#print axioms Xinghan.Plane.Frontier.across_node
#print axioms Xinghan.Plane.Frontier.both_even
#print axioms Xinghan.Plane.Frontier.darts_even
#print axioms Xinghan.Plane.Frontier.vertexMass.count
#print axioms Xinghan.Plane.Frontier.cuts.per_edge
#print axioms Xinghan.Plane.Frontier.faceCut.two
#print axioms Xinghan.Plane.Frontier.MaximalNet.cut_count
#print axioms Xinghan.Plane.Frontier.MaximalNet.even_mass
#print axioms Xinghan.Plane.Frontier.rimMinor.off
#print axioms Xinghan.Plane.Frontier.inner_mix
#print axioms Xinghan.Plane.Frontier.FullFan.rim_mix
#print axioms Xinghan.Plane.Frontier.FullFan.minor_cut
#print axioms Xinghan.Plane.Frontier.shadeLoad.eq
#print axioms Xinghan.Plane.Frontier.shadeLoad.go
#print axioms Xinghan.Plane.Frontier.sum_one_site
#print axioms Xinghan.Plane.Frontier.rimMinor.mass
#print axioms Xinghan.Plane.Frontier.all_load
#print axioms Xinghan.Plane.Frontier.MaximalNet.total_even
#print axioms Xinghan.Plane.Frontier.FullFan.odd_pair
#print axioms Xinghan.Plane.Frontier.FullFan.phase_change
#print axioms Xinghan.Plane.Frontier.FullFan.phase_same
#print axioms Xinghan.Plane.Frontier.FullFan.phase_next
#print axioms Xinghan.Plane.Frontier.FullFan.phase_five
#print axioms Xinghan.Plane.Frontier.FullFan.phase_ten
#print axioms Xinghan.Plane.Frontier.FullFan.no_hue_after_five
#print axioms Xinghan.Plane.Frontier.FullFan.two_same_phase
#print axioms Xinghan.Plane.Frontier.shade_mem
#print axioms Xinghan.Plane.Frontier.FullFan.chronicle_run
#print axioms Xinghan.Plane.Frontier.clock_five
#print axioms Xinghan.Plane.Frontier.clock_ten
#print axioms Xinghan.Plane.Frontier.FullFan.shade_five
#print axioms Xinghan.Plane.Frontier.FullFan.shade_ten
#print axioms Xinghan.Plane.Frontier.shade_sum
#print axioms Xinghan.Plane.Frontier.FullFan.shade_le
#print axioms Xinghan.Plane.Frontier.FullFan.shade_symm
#print axioms Xinghan.Plane.Frontier.FullFan.shade_two
#print axioms Xinghan.Plane.Frontier.FullFan.shade_unique
#print axioms Xinghan.Plane.Frontier.shadeLoad.odd_site
#print axioms Xinghan.Plane.Frontier.FullFan.all_phase
#print axioms Xinghan.Plane.Frontier.FullFan.odd_after_five
#print axioms Xinghan.Plane.Frontier.shield.moved
#print axioms Xinghan.Plane.Frontier.FullFan.shielded_move
#print axioms Xinghan.Plane.Frontier.FullFan.shielded_pair
#print axioms Xinghan.Plane.Frontier.FullFan.holds_pair
#print axioms Xinghan.Plane.Frontier.FullFan.bound_sides
#print axioms Xinghan.Plane.Frontier.FullFan.bound_middle
#print axioms Xinghan.Plane.Frontier.pairCost.rename
#print axioms Xinghan.Plane.Frontier.FullFan.pulse_inequality
#print axioms Xinghan.Plane.Frontier.pairCost.reverse
#print axioms Xinghan.Plane.Frontier.FullFan.costs_tight
#print axioms Xinghan.Plane.Frontier.turn_neighbours
#print axioms Xinghan.Plane.Frontier.three_sides
#print axioms Xinghan.Plane.Frontier.three_links
#print axioms Xinghan.Plane.Frontier.volTwo.count
#print axioms Xinghan.Plane.Frontier.pulse.pair_equal
#print axioms Xinghan.Plane.Frontier.FullFan.vol_at
#print axioms Xinghan.Plane.Frontier.FullFan.vol_same
#print axioms Xinghan.Plane.Frontier.FullFan.vol_adjacent
#print axioms Xinghan.Plane.Frontier.lostTwo.diff
#print axioms Xinghan.Plane.Frontier.FullFan.branch_same
#print axioms Xinghan.Plane.Frontier.FullFan.branch_sync
#print axioms Xinghan.Plane.Frontier.FullFan.branch_five
#print axioms Xinghan.Plane.Frontier.branchLoad.minimal
#print axioms Xinghan.Plane.Frontier.FullFan.five_both
#print axioms Xinghan.Plane.Frontier.FullFan.five_primitive
#print axioms Xinghan.Plane.Frontier.FullFan.equal_moved
#print axioms Xinghan.Plane.Frontier.region_part
#print axioms Xinghan.Plane.Frontier.MaximalNet.one_part
#print axioms Xinghan.Plane.Frontier.all_faces
#print axioms Xinghan.Plane.Frontier.MaximalNet.small_nodes
#print axioms Xinghan.Plane.Frontier.MaximalNet.dart_count
#print axioms Xinghan.Plane.Frontier.face_neighbours
#print axioms Xinghan.Plane.Frontier.MaximalNet.cut_edges
#print axioms Xinghan.Plane.Frontier.FullFan.cross_at
#print axioms Xinghan.Plane.Frontier.FullFan.cross_exact
#print axioms Xinghan.Plane.Frontier.FullFan.pulse_exact
#print axioms Xinghan.Plane.Frontier.FullFan.volume_step
#print axioms Xinghan.Plane.Frontier.FullFan.volume_dial
#print axioms Xinghan.Plane.Frontier.FullFan.signed_sum
#print axioms Xinghan.Plane.Frontier.FullFan.signed_ten
#print axioms Xinghan.Plane.Frontier.FullFan.signed_high
#print axioms Xinghan.Plane.Frontier.FullFan.return_permute
#print axioms Xinghan.Plane.Frontier.FullFan.return_sum
#print axioms Xinghan.Plane.Frontier.FullFan.return_cross
#print axioms Xinghan.Plane.Frontier.FullFan.trace_diff
#print axioms Xinghan.Plane.Frontier.FullFan.trace_zero
#print axioms Xinghan.Plane.Frontier.FullFan.trace_square
#print axioms Xinghan.Plane.Frontier.FullFan.trace_rigid
#print axioms Xinghan.Plane.Frontier.FullFan.change_on_net
#print axioms Xinghan.Plane.Frontier.FullFan.deep_change
#print axioms Xinghan.Plane.Frontier.siteDelta.zero
#print axioms Xinghan.Plane.Frontier.signedSite.nonneg
#print axioms Xinghan.Plane.Frontier.FullFan.site_score
#print axioms Xinghan.Plane.Frontier.FullFan.site_witness
#print axioms Xinghan.Plane.Frontier.FullFan.tally_lb
#print axioms Xinghan.Plane.Frontier.FullFan.tally_pos
#print axioms Xinghan.Plane.Frontier.arrowClose.safe
#print axioms Xinghan.Plane.Frontier.arrowRule.band
#print axioms Xinghan.Plane.Frontier.Film.apart
#print axioms Xinghan.Plane.Frontier.Film.next
#print axioms Xinghan.Plane.Frontier.Film.splice
#print axioms Xinghan.Plane.Frontier.Film.close
#print axioms Xinghan.Plane.Frontier.DiskSum.open_films
#print axioms Xinghan.Plane.Frontier.FullFan.open_films
#print axioms Xinghan.Plane.Frontier.wake.closed
#print axioms Xinghan.Plane.Frontier.wake.first
#print axioms Xinghan.Plane.Frontier.wake.last
#print axioms Xinghan.Plane.Frontier.openFilms.path
#print axioms Xinghan.Plane.Frontier.DiskSum.forced_path
#print axioms Xinghan.Plane.Frontier.tick_sum
#print axioms Xinghan.Plane.Frontier.FullFan.film
#print axioms Xinghan.Plane.Frontier.FullFan.forced_path
#print axioms Xinghan.Plane.Frontier.dialRun.active_interior
#print axioms Xinghan.Plane.Frontier.MirrorArrows.reverse
#print axioms Xinghan.Plane.Frontier.Coherent.along
#print axioms Xinghan.Plane.Frontier.Coherent.add_path
#print axioms Xinghan.Plane.Frontier.MirrorArrows.take
#print axioms Xinghan.Plane.Frontier.MirrorArrows.extend
#print axioms Xinghan.Plane.Frontier.MirrorArrows.split_iff
#print axioms Xinghan.Plane.Frontier.flipLit.twice
#print axioms Xinghan.Plane.Frontier.flipLit.ne
#print axioms Xinghan.Plane.Frontier.mirror_grid
#print axioms Xinghan.Plane.Frontier.splitArrows.grid
#print axioms Xinghan.Plane.Frontier.splitArrows.loop
#print axioms Xinghan.Plane.Frontier.DiskSum.grid_bind
#print axioms Xinghan.Plane.Frontier.FullFan.grid_bind
#print axioms Xinghan.Plane.Frontier.advanceLit.comm
#print axioms Xinghan.Plane.Frontier.Coiled.allowed
#print axioms Xinghan.Plane.Frontier.Coiled.moves
#print axioms Xinghan.Plane.Frontier.litHeight.opposite
#print axioms Xinghan.Plane.Frontier.chartHeight.forward
#print axioms Xinghan.Plane.Frontier.Coiled.short_step
#print axioms Xinghan.Plane.Frontier.Coiled.moved_endpoints
#print axioms Xinghan.Plane.Frontier.Coiled.lift_path
#print axioms Xinghan.Plane.Frontier.ArrowWalk.charge
#print axioms Xinghan.Plane.Frontier.ArrowWalk.odd
#print axioms Xinghan.Plane.Frontier.Film.joined_lock
#print axioms Xinghan.Plane.Frontier.Film.twist
#print axioms Xinghan.Plane.Frontier.Coiled.forces
#print axioms Xinghan.Plane.Frontier.Coiled.both_ways
#print axioms Xinghan.Plane.Frontier.DiskSum.twisted
#print axioms Xinghan.Plane.Frontier.FullFan.twisted_run
#print axioms Xinghan.Plane.Frontier.FullFan.two_orientations
#print axioms Xinghan.Plane.Frontier.verticalStep.leader
#print axioms Xinghan.Plane.Frontier.verticalStep.pass
#print axioms Xinghan.Plane.Frontier.two_skips
#print axioms Xinghan.Plane.Frontier.SingleTrack.vertical
#print axioms Xinghan.Plane.Frontier.SingleTrack.triple
#print axioms Xinghan.Plane.Frontier.SingleTrack.counts
#print axioms Xinghan.Plane.Frontier.SingleTrack.ten_shift
#print axioms Xinghan.Plane.Frontier.SingleTrack.five
#print axioms Xinghan.Plane.Frontier.SingleTrack.alternate
#print axioms Xinghan.Plane.Frontier.SingleTrack.shares
#print axioms Xinghan.Plane.Frontier.SingleTrack.four
#print axioms Xinghan.Plane.Frontier.SingleTrack.exchange
#print axioms Xinghan.Plane.Frontier.SingleTrack.sees_one
#print axioms Xinghan.Plane.Frontier.SingleTrack.rotation
#print axioms Xinghan.Plane.Frontier.verticalStep.swap
#print axioms Xinghan.Plane.Frontier.verticalStep.criterion
#print axioms Xinghan.Plane.Frontier.verticalStep.loop
#print axioms Xinghan.Plane.Frontier.turnsDown.half
#print axioms Xinghan.Plane.Frontier.twoPhases.round
#print axioms Xinghan.Plane.Frontier.verticalStep.rotation_iff
#print axioms Xinghan.Plane.Frontier.stayPut.cut
#print axioms Xinghan.Plane.Frontier.stayPut.jump
#print axioms Xinghan.Plane.Frontier.stayPut.iff_cut
#print axioms Xinghan.Plane.Frontier.rotorAt.runs
#print axioms Xinghan.Plane.Frontier.stayPut.test
#print axioms Xinghan.Plane.Frontier.FullFan.one_track
#print axioms Xinghan.Plane.Frontier.FullFan.always_one
#print axioms Xinghan.Plane.Frontier.MaximalNet.darts_exact
#print axioms Xinghan.Plane.Frontier.FullFan.edge_budget
#print axioms Xinghan.Plane.Frontier.pairCost.inside
#print axioms Xinghan.Plane.Frontier.FullFan.sides
#print axioms Xinghan.Plane.Frontier.FullFan.reflected
#print axioms Xinghan.Plane.Frontier.FullFan.sides_reverse
#print axioms Xinghan.Plane.Frontier.FullFan.opposite_sums
#print axioms Xinghan.Plane.Frontier.FullFan.any_opposites
#print axioms Xinghan.Plane.Frontier.FullFan.all_costs
#print axioms Xinghan.Plane.Frontier.FullFan.front_cost
#print axioms Xinghan.Plane.Frontier.FullFan.read_three
#print axioms Xinghan.Plane.Frontier.FullFan.holdBoth
#print axioms Xinghan.Plane.Frontier.FullFan.anchored
#print axioms Xinghan.Plane.Frontier.offsetPattern.moves
#print axioms Xinghan.Plane.Frontier.indicatedMoves.quiet
#print axioms Xinghan.Plane.Frontier.FullFan.locate
#print axioms Xinghan.Plane.Frontier.in_duo
#print axioms Xinghan.Plane.Frontier.FiveDuo.joined
#print axioms Xinghan.Plane.Frontier.FiveDuo.unique
#print axioms Xinghan.Plane.Frontier.FiveDuo.far
#print axioms Xinghan.Plane.Frontier.FiveDuo.sees
#print axioms Xinghan.Plane.Frontier.FiveDuo.links
#print axioms Xinghan.Plane.Frontier.FiveDuo.around
#print axioms Xinghan.Plane.Frontier.intoDuo.here
#print axioms Xinghan.Plane.Frontier.intoDuo.there
#print axioms Xinghan.Plane.Frontier.intoDuo.other
#print axioms Xinghan.Plane.Frontier.FiveDuo.inside
#print axioms Xinghan.Plane.Frontier.FiveDuo.impossible
#print axioms Xinghan.Plane.Frontier.FiveDuo.avoid
#print axioms Xinghan.Plane.Frontier.FiveDuo.thin
#print axioms Xinghan.Plane.Frontier.FiveDuo.no_wings
#print axioms Xinghan.Plane.Frontier.FullFan.no_diamond
#print axioms Xinghan.Plane.Frontier.FullFan.no_triple_five
#print axioms Xinghan.Plane.Frontier.branchLoad.floor
#print axioms Xinghan.Plane.Frontier.branchLoad.at_one
#print axioms Xinghan.Plane.Frontier.StarTransfer.sites
#print axioms Xinghan.Plane.Frontier.StarTransfer.low
#print axioms Xinghan.Plane.Frontier.FullFan.two_higher
#print axioms Xinghan.Plane.Frontier.StarTransfer.six
#print axioms Xinghan.Plane.Frontier.StarTransfer.five
#print axioms Xinghan.Plane.Frontier.extraSlots.sum_card
#print axioms Xinghan.Plane.Frontier.StarTransfer.people
#print axioms Xinghan.Plane.Frontier.StarTransfer.weight
#print axioms Xinghan.Plane.Frontier.StarTransfer.minimum
#print axioms Xinghan.Plane.Frontier.nearSet.hit
#print axioms Xinghan.Plane.Frontier.farSet.hit
#print axioms Xinghan.Plane.Frontier.EvenTape.all_five_again
#print axioms Xinghan.Plane.Frontier.lostTwo.live
#print axioms Xinghan.Plane.Frontier.FullFan.star_transfer
#print axioms Xinghan.Plane.Frontier.FullFan.twelve_moves
#print axioms Xinghan.Plane.Frontier.FullFan.between_fives
#print axioms Xinghan.Plane.Frontier.FullFan.two_high_or_few
#print axioms Xinghan.Plane.Frontier.forkAt.step
#print axioms Xinghan.Plane.Frontier.rimNext.forward
#print axioms Xinghan.Plane.Frontier.rimNext.path
#print axioms Xinghan.Plane.Frontier.rimNext.no_triangle
#print axioms Xinghan.Plane.Frontier.fiveAfter.range
#print axioms Xinghan.Plane.Frontier.rimNext.six_block
#print axioms Xinghan.Plane.Frontier.forkAt.same_idx
#print axioms Xinghan.Plane.Frontier.EvenTape.uncovered
#print axioms Xinghan.Plane.Frontier.EvenTape.moves_thrice
#print axioms Xinghan.Plane.Frontier.EvenTape.six_extra
#print axioms Xinghan.Plane.Frontier.extraSlots.min
#print axioms Xinghan.Plane.Frontier.extraSlots.cover
#print axioms Xinghan.Plane.Frontier.StarTransfer.both_extra
#print axioms Xinghan.Plane.Frontier.StarTransfer.min_pair
#print axioms Xinghan.Plane.Frontier.StarTransfer.seven_plus
#print axioms Xinghan.Plane.Frontier.StarTransfer.sixteen
#print axioms Xinghan.Plane.Frontier.StarTransfer.fourteen
#print axioms Xinghan.Plane.Frontier.StarTransfer.tight_neighbour
#print axioms Xinghan.Plane.Frontier.StarTransfer.tight_two
#print axioms Xinghan.Plane.Frontier.EvenTape.balance_at
#print axioms Xinghan.Plane.Frontier.EvenTape.sixteen_moves
#print axioms Xinghan.Plane.Frontier.FullFan.transfer_limits
#print axioms Xinghan.Plane.Frontier.port_zero
#print axioms Xinghan.Plane.Frontier.port_ok
#print axioms Xinghan.Plane.Frontier.port_cancel
#print axioms Xinghan.Plane.Frontier.pentagram.read
#print axioms Xinghan.Plane.Frontier.pentagram.good
#print axioms Xinghan.Plane.Frontier.pentagram.shift
#print axioms Xinghan.Plane.Frontier.pentagram.twice
#print axioms Xinghan.Plane.Frontier.four_offsets
#print axioms Xinghan.Plane.Frontier.pentagram.rotate
#print axioms Xinghan.Plane.Frontier.pentagram.onto
#print axioms Xinghan.Plane.Frontier.pentagram.place
#print axioms Xinghan.Plane.Frontier.pentagram.distinct
#print axioms Xinghan.Plane.Frontier.ports_three
#print axioms Xinghan.Plane.Frontier.pentagram.allowed
#print axioms Xinghan.Plane.Frontier.pentagram.interchange
#print axioms Xinghan.Plane.Frontier.port_absent
#print axioms Xinghan.Plane.Frontier.missesAt.unique
#print axioms Xinghan.Plane.Frontier.port_equal
#print axioms Xinghan.Plane.Frontier.port_translate
#print axioms Xinghan.Plane.Frontier.ringFills.tait
#print axioms Xinghan.Plane.Frontier.ringFills.iff
#print axioms Xinghan.Plane.Frontier.ringFills.test
#print axioms Xinghan.Plane.Frontier.ringFills.unique
#print axioms Xinghan.Plane.Frontier.starPorts.turn
#print axioms Xinghan.Plane.Frontier.ringFills.other
#print axioms Xinghan.Plane.Frontier.ringFills.dichotomy
#print axioms Xinghan.Plane.Frontier.ringFills.not_both
#print axioms Xinghan.Plane.Frontier.FullFan.natural_ring
#print axioms Xinghan.Plane.Frontier.FullFan.star_only
#print axioms Xinghan.Plane.Frontier.portFace.access
#print axioms Xinghan.Plane.Frontier.portFace.good
#print axioms Xinghan.Plane.Frontier.portOuter.value
#print axioms Xinghan.Plane.Frontier.portInner.fills
#print axioms Xinghan.Plane.Frontier.portInner.unique
#print axioms Xinghan.Plane.Frontier.portBack.diff_rule
#print axioms Xinghan.Plane.Frontier.portInner.step
#print axioms Xinghan.Plane.Frontier.portOuter.step
#print axioms Xinghan.Plane.Frontier.portFace.pulse_step
#print axioms Xinghan.Plane.Frontier.portInner.one
#print axioms Xinghan.Plane.Frontier.portTick.advance
#print axioms Xinghan.Plane.Frontier.portTick.start
#print axioms Xinghan.Plane.Frontier.portTick.read
#print axioms Xinghan.Plane.Frontier.portTick.sealed
#print axioms Xinghan.Plane.Frontier.DiskSum.no_star_lift
#print axioms Xinghan.Plane.Frontier.landing.mem
#print axioms Xinghan.Plane.Frontier.landing.guards
#print axioms Xinghan.Plane.Frontier.landing.first
#print axioms Xinghan.Plane.Frontier.landing.stays
#print axioms Xinghan.Plane.Frontier.landing.five
#print axioms Xinghan.Plane.Frontier.sharedLand.sub
#print axioms Xinghan.Plane.Frontier.sharedLand.two
#print axioms Xinghan.Plane.Frontier.sharedLand.cost
#print axioms Xinghan.Plane.Frontier.sharedLand.split
#print axioms Xinghan.Plane.Frontier.sharedLand.not_hit
#print axioms Xinghan.Plane.Frontier.sharedLand.twice
#print axioms Xinghan.Plane.Frontier.landing.smaller
#print axioms Xinghan.Plane.Frontier.landing.isolate
#print axioms Xinghan.Plane.Frontier.landing.eight
#print axioms Xinghan.Plane.Frontier.landing.large
#print axioms Xinghan.Plane.Frontier.FullFan.eight_out
#print axioms Xinghan.Plane.Frontier.recolouredSet.mem
#print axioms Xinghan.Plane.Frontier.recolouredSet.outer
#print axioms Xinghan.Plane.Frontier.recolouredSet.sole
#print axioms Xinghan.Plane.Frontier.shorePairs.mem
#print axioms Xinghan.Plane.Frontier.shorePairs.count
#print axioms Xinghan.Plane.Frontier.shorePairs.unique
#print axioms Xinghan.Plane.Frontier.landing.sole
#print axioms Xinghan.Plane.Frontier.driftEdges.translated
#print axioms Xinghan.Plane.Frontier.FullFan.inside_move
#print axioms Xinghan.Plane.Frontier.FullFan.drift_signal
#print axioms Xinghan.Plane.Frontier.FullFan.any_move
#print axioms Xinghan.Plane.Frontier.FullFan.drift_eight
#print axioms Xinghan.Plane.Frontier.FullFan.drift_six
#print axioms Xinghan.Plane.Frontier.thinFrame.fixed
#print axioms Xinghan.Plane.Frontier.netTape.moved
#print axioms Xinghan.Plane.Frontier.netTape.thin
#print axioms Xinghan.Plane.Frontier.FullFan.clamp
#print axioms Xinghan.Plane.Frontier.fourth_ink
#print axioms Xinghan.Plane.Frontier.fourth_move
#print axioms Xinghan.Plane.Frontier.fourth_swap
#print axioms Xinghan.Plane.Frontier.fourth_unchanged
#print axioms Xinghan.Plane.Frontier.verticalStep.apart
#print axioms Xinghan.Plane.Frontier.windPair.returning
#print axioms Xinghan.Plane.Frontier.windPair.first
#print axioms Xinghan.Plane.Frontier.windPair.last
#print axioms Xinghan.Plane.Frontier.Quartet.flip
#print axioms Xinghan.Plane.Frontier.Quartet.loop
#print axioms Xinghan.Plane.Frontier.Quartet.track
#print axioms Xinghan.Plane.Frontier.Quartet.opposite
#print axioms Xinghan.Plane.Frontier.Quartet.down
#print axioms Xinghan.Plane.Frontier.Quartet.impossible
#print axioms Xinghan.Plane.Frontier.Film.quartet
#print axioms Xinghan.Plane.Frontier.passesEdge.room
#print axioms Xinghan.Plane.Frontier.walk_passes
#print axioms Xinghan.Plane.Frontier.openFilms.passes
#print axioms Xinghan.Plane.Frontier.DiskSum.passes
#print axioms Xinghan.Plane.Frontier.MaximalNet.triangles
#print axioms Xinghan.Plane.Frontier.FullFan.passes
#print axioms Xinghan.Plane.Frontier.FullFan.drift_wide
#print axioms Xinghan.Plane.Frontier.FullFan.sixty_two
#print axioms Xinghan.Plane.Frontier.vacantInk.complete
#print axioms Xinghan.Plane.Frontier.Film.slid_time
#print axioms Xinghan.Plane.Frontier.Film.gap
#print axioms Xinghan.Plane.Frontier.walk_gap
#print axioms Xinghan.Plane.Frontier.openFilms.inside
#print axioms Xinghan.Plane.Frontier.DiskSum.inside
#print axioms Xinghan.Plane.Frontier.FullFan.inside
#print axioms Xinghan.Plane.Frontier.passesEdge.earlier
#print axioms Xinghan.Plane.Frontier.FullFan.two_passes
#print axioms Xinghan.Plane.Frontier.passesEdge.cut_size
#print axioms Xinghan.Plane.Frontier.FullFan.sixty_four
#print axioms Xinghan.Plane.Frontier.FullFan.small_cut_sum
#print axioms Xinghan.Plane.Frontier.loopTick.val
#print axioms Xinghan.Plane.Frontier.flagWalk.constant
#print axioms Xinghan.Plane.Frontier.flagWalk.count
#print axioms Xinghan.Plane.Frontier.flagWalk.close
#print axioms Xinghan.Plane.Frontier.readyFlag.exists_flag
#print axioms Xinghan.Plane.Frontier.readyFlag.thin
#print axioms Xinghan.Plane.Frontier.thinning_exists
#print axioms Xinghan.Plane.Frontier.hits.sum
#print axioms Xinghan.Plane.Frontier.hits.shift
#print axioms Xinghan.Plane.Frontier.noRunThree.bound
#print axioms Xinghan.Plane.Frontier.hits.low
#print axioms Xinghan.Plane.Frontier.hits.adjacent
#print axioms Xinghan.Plane.Frontier.alternatesAll.step
#print axioms Xinghan.Plane.Frontier.MarkTriangle.swap
#print axioms Xinghan.Plane.Frontier.recent.none
#print axioms Xinghan.Plane.Frontier.MarkTriangle.free
#print axioms Xinghan.Plane.Frontier.plusThree
#print axioms Xinghan.Plane.Frontier.plusStep
#print axioms Xinghan.Plane.Frontier.plusFour
#print axioms Xinghan.Plane.Frontier.MarkTriangle.next_seat
#print axioms Xinghan.Plane.Frontier.MarkTriangle.turn
#print axioms Xinghan.Plane.Frontier.MarkTriangle.five_switches
#print axioms Xinghan.Plane.Frontier.MarkTriangle.picks
#print axioms Xinghan.Plane.Frontier.Thinning.window
#print axioms Xinghan.Plane.Frontier.Thinning.advance
#print axioms Xinghan.Plane.Frontier.MarkTriangle.early
#print axioms Xinghan.Plane.Frontier.MarkTriangle.empty
#print axioms Xinghan.Plane.Frontier.MarkTriangle.round
#print axioms Xinghan.Plane.Frontier.trimStamp.fixed
#print axioms Xinghan.Plane.Frontier.trimStamp.sparse
#print axioms Xinghan.Plane.Frontier.trimStamp.thin
#print axioms Xinghan.Plane.Frontier.MarkTriangle.trim
#print axioms Xinghan.Plane.Frontier.trimStamp.outside
#print axioms Xinghan.Plane.Frontier.DiskSum.no_stamped
#print axioms Xinghan.Plane.Frontier.FullFan.no_stamped
#print axioms Xinghan.Plane.Frontier.loopJump
#print axioms Xinghan.Plane.Frontier.markRun.sparse
#print axioms Xinghan.Plane.Frontier.markRun.zero
#print axioms Xinghan.Plane.Frontier.markRun.meet
#print axioms Xinghan.Plane.Frontier.soonAt.fold
#print axioms Xinghan.Plane.Frontier.secondMark.catches_all
#print axioms Xinghan.Plane.Frontier.markRun.atlas
#print axioms Xinghan.Plane.Frontier.catches.recent
#print axioms Xinghan.Plane.Frontier.seenAtlas.side
#print axioms Xinghan.Plane.Frontier.seenAtlas.stamp
#print axioms Xinghan.Plane.Frontier.DiskSum.mark_overlap
#print axioms Xinghan.Plane.Frontier.FullFan.mark_overlap
#print axioms Xinghan.Plane.Frontier.dialRun.mark_run
#print axioms Xinghan.Plane.Frontier.dialRun.mark_border
#print axioms Xinghan.Plane.Frontier.FullFan.second_overlap
#print axioms Xinghan.Plane.Frontier.markRun.extend
#print axioms Xinghan.Plane.Frontier.dialRun.ten_tail
#print axioms Xinghan.Plane.Frontier.FullFan.late_transfer
#print axioms Xinghan.Plane.Frontier.recursTwenty.mod
#print axioms Xinghan.Plane.Frontier.recursTwenty.same
#print axioms Xinghan.Plane.Frontier.passesTwo.at_offset
#print axioms Xinghan.Plane.Frontier.passesThree.pass
#print axioms Xinghan.Plane.Frontier.FullFan.three_frames
#print axioms Xinghan.Plane.Frontier.FullFan.three_small
#print axioms Xinghan.Plane.Frontier.recursTwenty.inside
#print axioms Xinghan.Plane.Frontier.passesThree.window
#print axioms Xinghan.Plane.Frontier.FullFan.sixty_six
#print axioms Xinghan.Plane.Frontier.quarterBeat.vacant
#print axioms Xinghan.Plane.Frontier.quarterBeat.side
#print axioms Xinghan.Plane.Frontier.quarterBeat.pair
#print axioms Xinghan.Plane.Frontier.startsHand.keep
#print axioms Xinghan.Plane.Frontier.startsHand.echo
#print axioms Xinghan.Plane.Frontier.quarterBeat.charge
#print axioms Xinghan.Plane.Frontier.recursTwenty.pitch
#print axioms Xinghan.Plane.Frontier.quarterBeat.price
#print axioms Xinghan.Plane.Frontier.quarterBeat.two
#print axioms Xinghan.Plane.Frontier.FullFan.next_any
#print axioms Xinghan.Plane.Frontier.linkPrice.sum
#print axioms Xinghan.Plane.Frontier.FullFan.link_two
#print axioms Xinghan.Plane.Frontier.FullFan.link_score
#print axioms Xinghan.Plane.Frontier.FullFan.link_tight
#print axioms Xinghan.Plane.Frontier.acrossCount.symm
#print axioms Xinghan.Plane.Frontier.acrossMark.back
#print axioms Xinghan.Plane.Frontier.acrossMark.tick
#print axioms Xinghan.Plane.Frontier.wheel_count_le
#print axioms Xinghan.Plane.Frontier.every_four
#print axioms Xinghan.Plane.Frontier.quarterBeat.spoke_count
#print axioms Xinghan.Plane.Frontier.echoCost.count
#print axioms Xinghan.Plane.Frontier.FullFan.wires
#print axioms Xinghan.Plane.Frontier.FullFan.wires_back
#print axioms Xinghan.Plane.Frontier.FullFan.two_dirs
#print axioms Xinghan.Plane.Frontier.wireScore.sum
#print axioms Xinghan.Plane.Frontier.FullFan.wire_edges
#print axioms Xinghan.Plane.Frontier.FullFan.wire_mem
#print axioms Xinghan.Plane.Frontier.quarterBeat.at_wire
#print axioms Xinghan.Plane.Frontier.FullFan.wheel_cost
#print axioms Xinghan.Plane.Frontier.FullFan.wheel_degree
#print axioms Xinghan.Plane.Frontier.rotorAt.quarters
#print axioms Xinghan.Plane.Frontier.quarterBeat.not_fixed
#print axioms Xinghan.Plane.Frontier.MaximalNet.wheel_count
#print axioms Xinghan.Plane.Frontier.FullFan.five_passes
#print axioms Xinghan.Plane.Frontier.netArcs.mem
#print axioms Xinghan.Plane.Frontier.netArcs.mono
#print axioms Xinghan.Plane.Frontier.netArcs.grow
#print axioms Xinghan.Plane.Frontier.growsFrom.build
#print axioms Xinghan.Plane.Frontier.growsFrom.count
#print axioms Xinghan.Plane.Frontier.connected_growth
#print axioms Xinghan.Plane.Frontier.passingArcs.total
#print axioms Xinghan.Plane.Frontier.passingArcs.short
#print axioms Xinghan.Plane.Frontier.colour_exchange
#print axioms Xinghan.Plane.Frontier.passingArcs.contains
#print axioms Xinghan.Plane.Frontier.walk_present
#print axioms Xinghan.Plane.Frontier.FullFan.pass_cost
#print axioms Xinghan.Plane.Frontier.lostTwo.pair_bound
#print axioms Xinghan.Plane.Frontier.nearSet.bound
#print axioms Xinghan.Plane.Frontier.rotorAt.no_pause
#print axioms Xinghan.Plane.Frontier.odd_pass_slots
#print axioms Xinghan.Plane.Frontier.FullFan.pass_sum
#print axioms Xinghan.Plane.Frontier.FullFan.seven_passes
#print axioms Xinghan.Plane.Frontier.FullFan.pass_limits
#print axioms Xinghan.Plane.Frontier.heldBy.grows
#print axioms Xinghan.Plane.Frontier.netArcs.book
#print axioms Xinghan.Plane.Frontier.passingArcs.moved
#print axioms Xinghan.Plane.Frontier.FullFan.pass_upper
#print axioms Xinghan.Plane.Frontier.acrossMark.forward
#print axioms Xinghan.Plane.Frontier.passingArcs.normal
#print axioms Xinghan.Plane.Frontier.passingArcs.empty_of_rest
#print axioms Xinghan.Plane.Frontier.lostTwo.pair_exact
#print axioms Xinghan.Plane.Frontier.FullFan.pass_tree
#print axioms Xinghan.Plane.Frontier.nearby_ten
#print axioms Xinghan.Plane.Frontier.FullFan.pass_slots
#print axioms Xinghan.Plane.Frontier.FullFan.pass_identity
#print axioms Xinghan.Plane.Frontier.pairCloud.flat
#print axioms Xinghan.Plane.Frontier.flipOne.here
#print axioms Xinghan.Plane.Frontier.flipOne.there
#print axioms Xinghan.Plane.Frontier.flipOne.same
#print axioms Xinghan.Plane.Frontier.merge_one
#print axioms Xinghan.Plane.Frontier.cloudSum.merge
#print axioms Xinghan.Plane.Frontier.splitsAt.merged
#print axioms Xinghan.Plane.Frontier.cloudSum.once
#print axioms Xinghan.Plane.Frontier.cloudSum.divisible
#print axioms Xinghan.Plane.Frontier.splitsAt.times
#print axioms Xinghan.Plane.Frontier.plant.splits
#print axioms Xinghan.Plane.Frontier.siteWeight.plant_at
#print axioms Xinghan.Plane.Frontier.edgeReading.illegal
#print axioms Xinghan.Plane.Frontier.probeSum.edge_step
#print axioms Xinghan.Plane.Frontier.probeSum.divisible
#print axioms Xinghan.Plane.Frontier.SwapFamily.panel
#print axioms Xinghan.Plane.Frontier.SwapFamily.divisible
#print axioms Xinghan.Plane.Frontier.huePairs.ne
#print axioms Xinghan.Plane.Frontier.huePairs.size
#print axioms Xinghan.Plane.Frontier.hueMinor.away
#print axioms Xinghan.Plane.Frontier.hueMinor.total
#print axioms Xinghan.Plane.Frontier.hueMinor.splits
#print axioms Xinghan.Plane.Frontier.pinWeight.splits
#print axioms Xinghan.Plane.Frontier.SwapFamily.pair_power
#print axioms Xinghan.Plane.Frontier.legalPanel.closed
#print axioms Xinghan.Plane.Frontier.hueMinor.denominator
#print axioms Xinghan.Plane.Frontier.hueMinor.size
#print axioms Xinghan.Plane.Frontier.hueDelta.shift
#print axioms Xinghan.Plane.Frontier.hueMinor.shift
#print axioms Xinghan.Plane.Frontier.apartOver.flip
#print axioms Xinghan.Plane.Frontier.apartOver.unitL
#print axioms Xinghan.Plane.Frontier.apartOver.pair
#print axioms Xinghan.Plane.Frontier.apartOver.powerL
#print axioms Xinghan.Plane.Frontier.apartOver.power
#print axioms Xinghan.Plane.Frontier.dividesOver.multiply
#print axioms Xinghan.Plane.Frontier.apartOver.product
#print axioms Xinghan.Plane.Frontier.dividesOver.product
#print axioms Xinghan.Plane.Frontier.dividesOver.bound
#print axioms Xinghan.Plane.Frontier.poly_sum_bound
#print axioms Xinghan.Plane.Frontier.poly_product_bound
#print axioms Xinghan.Plane.Frontier.poly_product_small
#print axioms Xinghan.Plane.Frontier.poly_product_linear
#print axioms Xinghan.Plane.Frontier.hueMinor.bound
#print axioms Xinghan.Plane.Frontier.pinWeight.bound
#print axioms Xinghan.Plane.Frontier.edgeReading.bound
#print axioms Xinghan.Plane.Frontier.colourMoment.bound
#print axioms Xinghan.Plane.Frontier.splitLines.degree
#print axioms Xinghan.Plane.Frontier.SwapFamily.many
#print axioms Xinghan.Plane.Frontier.SwapFamily.short
#print axioms Xinghan.Plane.Frontier.dividesOver.endpoints
#print axioms Xinghan.Plane.Frontier.SwapFamily.endpoints
#print axioms Xinghan.Plane.Frontier.hueDelta.mapped
#print axioms Xinghan.Plane.Frontier.hueMinor.mapped
#print axioms Xinghan.Plane.Frontier.colourMoment.mapped
#print axioms Xinghan.Plane.Frontier.hueDelta.regular
#print axioms Xinghan.Plane.Frontier.fromTo.left
#print axioms Xinghan.Plane.Frontier.fromTo.right
#print axioms Xinghan.Plane.Frontier.fromTo.line
#print axioms Xinghan.Plane.Frontier.fromTo.lines
#print axioms Xinghan.Plane.Frontier.swatch.positive
#print axioms Xinghan.Plane.Frontier.swatch.inj
#print axioms Xinghan.Plane.Frontier.sampleHue.inj
#print axioms Xinghan.Plane.Frontier.sampleHue.slot
#print axioms Xinghan.Plane.Frontier.huePairs.exclusive
#print axioms Xinghan.Plane.Frontier.sampleHue.different
#print axioms Xinghan.Plane.Frontier.sampleHue.distinct
#print axioms Xinghan.Plane.Frontier.sampleHue.available
#print axioms Xinghan.Plane.Frontier.independentSlopes.vanish
#print axioms Xinghan.Plane.Frontier.independentSlopes.compare
#print axioms Xinghan.Plane.Frontier.SwapFamily.vanish
#print axioms Xinghan.Plane.Frontier.SwapFamily.same_weight
#print axioms Xinghan.Plane.Frontier.SwapFamily.below_eight
#print axioms Xinghan.Plane.Frontier.SwapFamily.at_eight
#print axioms Xinghan.Plane.Frontier.smallPalette.push
#print axioms Xinghan.Plane.Frontier.smallPalette.same
#print axioms Xinghan.Plane.Frontier.smallPalette.nonzero
#print axioms Xinghan.Plane.Frontier.hueMinor.constant
#print axioms Xinghan.Plane.Frontier.hueMinor.regular
#print axioms Xinghan.Plane.Frontier.colourMoment.recover
#print axioms Xinghan.Plane.Frontier.SwapFamily.field_vanish
#print axioms Xinghan.Plane.Frontier.SwapFamily.field_seven
#print axioms Xinghan.Plane.Frontier.recordDots.mem
#print axioms Xinghan.Plane.Frontier.recordDots.size
#print axioms Xinghan.Plane.Frontier.arcPorts.mem
#print axioms Xinghan.Plane.Frontier.arcPorts.covers
#print axioms Xinghan.Plane.Frontier.arcPorts.size
#print axioms Xinghan.Plane.Frontier.arcPorts.proper
#print axioms Xinghan.Plane.Frontier.FullFan.port_size
#print axioms Xinghan.Plane.Frontier.FullFan.seven_dots
#print axioms Xinghan.Plane.Frontier.FullFan.eight_dots
#print axioms Xinghan.Plane.Frontier.hueSize
#print axioms Xinghan.Plane.Frontier.huePower.silent
#print axioms Xinghan.Plane.Frontier.huePower.four
#print axioms Xinghan.Plane.Frontier.huePower.two
#print axioms Xinghan.Plane.Frontier.huePower.plus
#print axioms Xinghan.Plane.Frontier.huePower.minus
#print axioms Xinghan.Plane.Frontier.huePower.cube
#print axioms Xinghan.Plane.Frontier.huePower.frobenius
#print axioms Xinghan.Plane.Frontier.huePower.three
#print axioms Xinghan.Plane.Frontier.huePower.high
#print axioms Xinghan.Plane.Frontier.huePower.silent4
#print axioms Xinghan.Plane.Frontier.huePower.silent5
#print axioms Xinghan.Plane.Frontier.fiveAvoid.expand
#print axioms Xinghan.Plane.Frontier.fiveAvoid.sum
#print axioms Xinghan.Plane.Frontier.rimAvoids.unique
#print axioms Xinghan.Plane.Frontier.fiveAvoid.as_product
#print axioms Xinghan.Plane.Frontier.fiveAvoid.nonzero
#print axioms Xinghan.Plane.Frontier.rimAvoids.score
#print axioms Xinghan.Plane.Frontier.rimCycleOK.opens
#print axioms Xinghan.Plane.Frontier.rimCycleOK.shut
#print axioms Xinghan.Plane.Frontier.moreDots.count
#print axioms Xinghan.Plane.Frontier.spotReading.add
#print axioms Xinghan.Plane.Frontier.fieldMoment.add_two
#print axioms Xinghan.Plane.Frontier.openSignal.decompose
#print axioms Xinghan.Plane.Frontier.SwapFamily.small_signal
#print axioms Xinghan.Plane.Frontier.SwapFamily.five_silent
#print axioms Xinghan.Plane.Frontier.sampleSum.strip
#print axioms Xinghan.Plane.Frontier.sampleSum.raise
#print axioms Xinghan.Plane.Frontier.siteTones.present
#print axioms Xinghan.Plane.Frontier.sampleSum.part
#print axioms Xinghan.Plane.Frontier.sampleSum.raise_part
#print axioms Xinghan.Plane.Frontier.tonePart.total
#print axioms Xinghan.Plane.Frontier.siteTones.pick
#print axioms Xinghan.Plane.Frontier.dotBudget.jump
#print axioms Xinghan.Plane.Frontier.dotBudget.mono
#print axioms Xinghan.Plane.Frontier.sampleSum.detect
#print axioms Xinghan.Plane.Frontier.sampleSum.live
#print axioms Xinghan.Plane.Frontier.sampleSum.witness
#print axioms Xinghan.Plane.Frontier.edgeReading.good
#print axioms Xinghan.Plane.Frontier.doorWeight.good
#print axioms Xinghan.Plane.Frontier.doorWeight.total
#print axioms Xinghan.Plane.Frontier.SwapFamily.signal_iff
#print axioms Xinghan.Plane.Frontier.SwapFamily.signal_range
#print axioms Xinghan.Plane.Frontier.SwapFamily.open_count
#print axioms Xinghan.Plane.Frontier.huePower.hit
#print axioms Xinghan.Plane.Frontier.huePower.odd
#print axioms Xinghan.Plane.Frontier.fieldMoment.every
#print axioms Xinghan.Plane.Frontier.fieldMoment.nil
#print axioms Xinghan.Plane.Frontier.fieldMoment.insert
#print axioms Xinghan.Plane.Frontier.fieldMoment.count
#print axioms Xinghan.Plane.Frontier.fieldMoment.parity
#print axioms Xinghan.Plane.Frontier.openSignal.tips
#print axioms Xinghan.Plane.Frontier.openSignal.parity
#print axioms Xinghan.Plane.Frontier.tripleHit.total
#print axioms Xinghan.Plane.Frontier.tipCount.budget
#print axioms Xinghan.Plane.Frontier.tipPairs.budget
#print axioms Xinghan.Plane.Frontier.dotBudget.layer
#print axioms Xinghan.Plane.Frontier.tipPairs.layer
#print axioms Xinghan.Plane.Frontier.tipPairs.test
#print axioms Xinghan.Plane.Frontier.tipCount.layer
#print axioms Xinghan.Plane.Frontier.tipCount.sound
#print axioms Xinghan.Plane.Frontier.tipCount.test
#print axioms Xinghan.Plane.Frontier.legalPanel.mem
#print axioms Xinghan.Plane.Frontier.arcPorts.palette
#print axioms Xinghan.Plane.Frontier.MaximalNet.port_size
#print axioms Xinghan.Plane.Frontier.arcPorts.odd
#print axioms Xinghan.Plane.Frontier.odd_row_iff
#print axioms Xinghan.Plane.Frontier.real_plane_of_odd_row
#print axioms Xinghan.Plane.Frontier.FullFan.port_cycle
#print axioms Xinghan.Plane.Frontier.FullFan.port_close
#print axioms Xinghan.Plane.Frontier.FullFan.port_odd
#print axioms Xinghan.Plane.Frontier.odd_five_iff
#print axioms Xinghan.Plane.Frontier.real_plane_of_odd_five
#print axioms Xinghan.Plane.Frontier.huePower.char
#print axioms Xinghan.Plane.Frontier.barBox.times
#print axioms Xinghan.Plane.Frontier.barBox.trace
#print axioms Xinghan.Plane.Frontier.barBox.loop
#print axioms Xinghan.Plane.Frontier.Box2.left_total
#print axioms Xinghan.Plane.Frontier.Box2.right_total
#print axioms Xinghan.Plane.Frontier.Box2.trace_total
#print axioms Xinghan.Plane.Frontier.Box2.loop_total
#print axioms Xinghan.Plane.Frontier.spokeWeight.moment
#print axioms Xinghan.Plane.Frontier.spokeWeight.first
#print axioms Xinghan.Plane.Frontier.spokeBox.total
#print axioms Xinghan.Plane.Frontier.bandTrace.quadratic
#print axioms Xinghan.Plane.Frontier.bandTrace.silent
#print axioms Xinghan.Plane.Frontier.bandTrace.one
#print axioms Xinghan.Plane.Frontier.bandLead.edge
#print axioms Xinghan.Plane.Frontier.bandLead.proper
#print axioms Xinghan.Plane.Frontier.bandRow.loop
#print axioms Xinghan.Plane.Frontier.bandRow.total
#print axioms Xinghan.Plane.Frontier.bandScore.zero
#print axioms Xinghan.Plane.Frontier.bandScore.one
#print axioms Xinghan.Plane.Frontier.bandScore.any
#print axioms Xinghan.Plane.Frontier.spokeWeight.legal
#print axioms Xinghan.Plane.Frontier.five_all
#print axioms Xinghan.Plane.Frontier.bandRow.legal
#print axioms Xinghan.Plane.Frontier.bandOK.extend
#print axioms Xinghan.Plane.Frontier.setBranch.inj
#print axioms Xinghan.Plane.Frontier.branchTip.inj
#print axioms Xinghan.Plane.Frontier.bandEdge.inj
#print axioms Xinghan.Plane.Frontier.liftEdge.inj
#print axioms Xinghan.Plane.Frontier.bandGraph.card
#print axioms Xinghan.Plane.Frontier.Patched.card
#print axioms Xinghan.Plane.Frontier.portProduct4
#print axioms Xinghan.Plane.Frontier.portProduct5
#print axioms Xinghan.Plane.Frontier.bandEdge.product
#print axioms Xinghan.Plane.Frontier.ringProduct.total
#print axioms Xinghan.Plane.Frontier.bandEdge.read
#print axioms Xinghan.Plane.Frontier.bandGraph.read
#print axioms Xinghan.Plane.Frontier.bandGraph.spots
#print axioms Xinghan.Plane.Frontier.bandGraph.factor
#print axioms Xinghan.Plane.Frontier.bandGraph.total
#print axioms Xinghan.Plane.Frontier.centerDots.spots
#print axioms Xinghan.Plane.Frontier.localTrace.score
#print axioms Xinghan.Plane.Frontier.bandGraph.keep
#print axioms Xinghan.Plane.Frontier.bandGraph.transfer
#print axioms Xinghan.Plane.Frontier.bandGraph.mute
#print axioms Xinghan.Plane.Frontier.bandGraph.units
#print axioms Xinghan.Plane.Frontier.bandGraph.floor
#print axioms Xinghan.Plane.Frontier.tipCount.any
#print axioms Xinghan.Plane.Frontier.bandGraph.lifts
#print axioms Xinghan.Plane.Frontier.markBand.card
#print axioms Xinghan.Plane.Frontier.bandGraph.high
#print axioms Xinghan.Plane.Frontier.belt_slots
#print axioms Xinghan.Plane.Frontier.beltEdge.inverse
#print axioms Xinghan.Plane.Frontier.beltEdge.inj
#print axioms Xinghan.Plane.Frontier.beltGate.apart
#print axioms Xinghan.Plane.Frontier.beltBase.card
#print axioms Xinghan.Plane.Frontier.beltBase.painted
#print axioms Xinghan.Plane.Frontier.beltBase.fits
#print axioms Xinghan.Plane.Frontier.beltAssembly.size
#print axioms Xinghan.Plane.Frontier.beltAssembly.live
#print axioms Xinghan.Plane.Frontier.beltAssembly.low
#print axioms Xinghan.Plane.Frontier.aroundBelt.unbounded
#print axioms Xinghan.Plane.Frontier.names_count
#print axioms Xinghan.Plane.Frontier.roll3.third
#print axioms Xinghan.Plane.Frontier.reverseArc.twice
#print axioms Xinghan.Plane.Frontier.follows.names
#print axioms Xinghan.Plane.Frontier.triTied.one
#print axioms Xinghan.Plane.Frontier.triMap.edge_floor
#print axioms Xinghan.Plane.Frontier.triMap.node_floor
#print axioms Xinghan.Plane.Frontier.triMap.sphere
#print axioms Xinghan.Plane.Frontier.fromEdge.simple
#print axioms Xinghan.Plane.Frontier.triMap.drawn
#print axioms Xinghan.Plane.Frontier.bandGraph.edge_type
#print axioms Xinghan.Plane.Frontier.wallEnds.all
#print axioms Xinghan.Plane.Frontier.floorCode.outside
#print axioms Xinghan.Plane.Frontier.four_slots
#print axioms Xinghan.Plane.Frontier.floorCode.inside
#print axioms Xinghan.Plane.Frontier.floorCode.onto
#print axioms Xinghan.Plane.Frontier.tile_three
#print axioms Xinghan.Plane.Frontier.walkRim.sides
#print axioms Xinghan.Plane.Frontier.floorCode.steps
#print axioms Xinghan.Plane.Frontier.wallEnds.hits
#print axioms Xinghan.Plane.Frontier.tileRead.rim
#print axioms Xinghan.Plane.Frontier.tileRead.base
#print axioms Xinghan.Plane.Frontier.tileRead.outer
#print axioms Xinghan.Plane.Frontier.tileRead.inner
#print axioms Xinghan.Plane.Frontier.tileRead.cell
#print axioms Xinghan.Plane.Frontier.floorCode.tied
#print axioms Xinghan.Plane.Frontier.aroundBelt.plane
#print axioms Xinghan.Plane.Frontier.beltBase.reverse
#print axioms Xinghan.Plane.Frontier.beltBase.no_back
#print axioms Xinghan.Plane.Frontier.beltBase.single
#print axioms Xinghan.Plane.Frontier.branchTip.inside
#print axioms Xinghan.Plane.Frontier.bandEdge.no_back
#print axioms Xinghan.Plane.Frontier.bandGraph.single
#print axioms Xinghan.Plane.Frontier.wallMap.mem
#print axioms Xinghan.Plane.Frontier.wallMap.back
#print axioms Xinghan.Plane.Frontier.wallMap.other
#print axioms Xinghan.Plane.Frontier.wallMap.image
#print axioms Xinghan.Plane.Frontier.wallMap.inj
#print axioms Xinghan.Plane.Frontier.wallMap.card
#print axioms Xinghan.Plane.Frontier.wallMap.edges
#print axioms Xinghan.Plane.Frontier.wallMap.signals
#print axioms Xinghan.Plane.Frontier.wallMap.tips
#print axioms Xinghan.Plane.Frontier.arcPorts.single
#print axioms Xinghan.Plane.Frontier.arcPorts.exact
#print axioms Xinghan.Plane.Frontier.singleWall.normalize
#print axioms Xinghan.Plane.Frontier.aroundBelt.moves
#print axioms Xinghan.Plane.Frontier.aroundBelt.single
#print axioms Xinghan.Plane.Frontier.aroundBelt.actual
#print axioms Xinghan.Plane.Frontier.no_row_ceiling
#print axioms Xinghan.Plane.Frontier.no_fixed_layers
#print axioms Xinghan.Plane.Frontier.huePower.add_ne
#print axioms Xinghan.Plane.Frontier.huePower.third
#print axioms Xinghan.Plane.Frontier.huePower.triangle
#print axioms Xinghan.Plane.Frontier.huePower.four_terms
#print axioms Xinghan.Plane.Frontier.armFlow.polar
#print axioms Xinghan.Plane.Frontier.armFlow.total
#print axioms Xinghan.Plane.Frontier.spokeWeight.square
#print axioms Xinghan.Plane.Frontier.spokeBox.move
#print axioms Xinghan.Plane.Frontier.armFlow.single
#print axioms Xinghan.Plane.Frontier.armFlow.expand
#print axioms Xinghan.Plane.Frontier.atSide.reading
#print axioms Xinghan.Plane.Frontier.localTrace.arm
#print axioms Xinghan.Plane.Frontier.armCore.fold
#print axioms Xinghan.Plane.Frontier.localTrace.side
#print axioms Xinghan.Plane.Frontier.localTrace.equal_test
#print axioms Xinghan.Plane.Frontier.rowEdge.cut
#print axioms Xinghan.Plane.Frontier.huePower.reduce
#print axioms Xinghan.Plane.Frontier.rowIn.join
#print axioms Xinghan.Plane.Frontier.huePower.translate
#print axioms Xinghan.Plane.Frontier.huePower.one_x
#print axioms Xinghan.Plane.Frontier.huePower.one_l
#print axioms Xinghan.Plane.Frontier.oneRow.fixes
#print axioms Xinghan.Plane.Frontier.oneRow.sum
#print axioms Xinghan.Plane.Frontier.portProduct7
#print axioms Xinghan.Plane.Frontier.armTest.read
#print axioms Xinghan.Plane.Frontier.beltBase.product
#print axioms Xinghan.Plane.Frontier.beltBase.joined
#print axioms Xinghan.Plane.Frontier.pegMark.spots
#print axioms Xinghan.Plane.Frontier.beltAssembly.sum
#print axioms Xinghan.Plane.Frontier.armTile.fold
#print axioms Xinghan.Plane.Frontier.beltAssembly.poles
#print axioms Xinghan.Plane.Frontier.huePower.pole
#print axioms Xinghan.Plane.Frontier.huePower.dual
#print axioms Xinghan.Plane.Frontier.gapThree.join
#print axioms Xinghan.Plane.Frontier.beltAssembly.unit
#print axioms Xinghan.Plane.Frontier.sideMark.count
#print axioms Xinghan.Plane.Frontier.sideMark.small
#print axioms Xinghan.Plane.Frontier.aroundBelt.witness
#print axioms Xinghan.Plane.Frontier.threeHere.at_root
#print axioms Xinghan.Plane.Frontier.shiftHue.edge
#print axioms Xinghan.Plane.Frontier.shiftHue.inj
#print axioms Xinghan.Plane.Frontier.shiftHue.twice
#print axioms Xinghan.Plane.Frontier.threeHere.total
#print axioms Xinghan.Plane.Frontier.threeHere.spots
#print axioms Xinghan.Plane.Frontier.shiftTotal.move
#print axioms Xinghan.Plane.Frontier.shiftTotal.start
#print axioms Xinghan.Plane.Frontier.shiftTotal.stop
#print axioms Xinghan.Plane.Frontier.shiftTotal.step
#print axioms Xinghan.Plane.Frontier.moreDots.peel
#print axioms Xinghan.Plane.Frontier.shiftTotal.reduce
#print axioms Xinghan.Plane.Frontier.fieldMoment.root
#print axioms Xinghan.Plane.Frontier.tipCount.root
#print axioms Xinghan.Plane.Frontier.bandGraph.root_floor
#print axioms Xinghan.Plane.Frontier.aroundBelt.cost
#print axioms Xinghan.Plane.Frontier.aroundBelt.minimum
#print axioms Xinghan.Plane.Frontier.aroundBelt.minimum_actual
#print axioms Xinghan.Plane.Frontier.shadeCount.both
#print axioms Xinghan.Plane.Frontier.arcPorts.shade_limit
#print axioms Xinghan.Plane.Frontier.arcPorts.bounded
#print axioms Xinghan.Plane.Frontier.badShade.none
#print axioms Xinghan.Plane.Frontier.shadeMix.bit
#print axioms Xinghan.Plane.Frontier.shadeMix.total
#print axioms Xinghan.Plane.Frontier.cutBound.loss
#print axioms Xinghan.Plane.Frontier.cutBound.triple
#print axioms Xinghan.Plane.Frontier.cutBound.flat
#print axioms Xinghan.Plane.Frontier.shadeFactor.bit
#print axioms Xinghan.Plane.Frontier.shadeFactor.prod
#print axioms Xinghan.Plane.Frontier.cutBound.one
#print axioms Xinghan.Plane.Frontier.cutBound.identity
#print axioms Xinghan.Plane.Frontier.cutBound.indicator
#print axioms Xinghan.Plane.Frontier.commonBits.colour
#print axioms Xinghan.Plane.Frontier.arcPorts.full_bound
#print axioms Xinghan.Plane.Frontier.arcPorts.shrink
#print axioms Xinghan.Plane.Frontier.three_cuts_iff
#print axioms Xinghan.Plane.Frontier.real_plane_of_three_cuts
#print axioms Xinghan.Plane.Frontier.arcPorts.flat_weight
#print axioms Xinghan.Plane.Frontier.dotMate.power
#print axioms Xinghan.Plane.Frontier.dotMate.square
#print axioms Xinghan.Plane.Frontier.spotReading.mate
#print axioms Xinghan.Plane.Frontier.cutBound.mate
#print axioms Xinghan.Plane.Frontier.cutBound.parities
#print axioms Xinghan.Plane.Frontier.dotMate.total
#print axioms Xinghan.Plane.Frontier.cutBound.low_mate
#print axioms Xinghan.Plane.Frontier.arcPorts.twins
#print axioms Xinghan.Plane.Frontier.bitSign.mix
#print axioms Xinghan.Plane.Frontier.bitSign.ortho
#print axioms Xinghan.Plane.Frontier.signRow.mix
#print axioms Xinghan.Plane.Frontier.signRow.ortho
#print axioms Xinghan.Plane.Frontier.signScan.one
#print axioms Xinghan.Plane.Frontier.signScan.pair
#print axioms Xinghan.Plane.Frontier.signScan.triple
#print axioms Xinghan.Plane.Frontier.shadeSet.mem
#print axioms Xinghan.Plane.Frontier.cutBound.joint
#print axioms Xinghan.Plane.Frontier.cubeTotal.joint
#print axioms Xinghan.Plane.Frontier.cutBound.cube
#print axioms Xinghan.Plane.Frontier.cutBound.positive
#print axioms Xinghan.Plane.Frontier.cube_goal_iff
#print axioms Xinghan.Plane.Frontier.real_plane_of_cube
#print axioms Xinghan.Plane.Frontier.signRow.comm
#print axioms Xinghan.Plane.Frontier.signRow.add
#print axioms Xinghan.Plane.Frontier.signRow.spot
#print axioms Xinghan.Plane.Frontier.signRow.edge
#print axioms Xinghan.Plane.Frontier.signRow.near
#print axioms Xinghan.Plane.Frontier.signScan.near
#print axioms Xinghan.Plane.Frontier.signScan.around
#print axioms Xinghan.Plane.Frontier.signScan.fiber
#print axioms Xinghan.Plane.Frontier.markCube.read
#print axioms Xinghan.Plane.Frontier.markCube.zeroKey
#print axioms Xinghan.Plane.Frontier.cubeTotal.count
#print axioms Xinghan.Plane.Frontier.markCube.bound
#print axioms Xinghan.Plane.Frontier.markCube.detect
#print axioms Xinghan.Plane.Frontier.signRow.pm
#print axioms Xinghan.Plane.Frontier.posShade.spectrum
#print axioms Xinghan.Plane.Frontier.shadeMix.double
#print axioms Xinghan.Plane.Frontier.shadeMix.relabel
#print axioms Xinghan.Plane.Frontier.posShade.cube
#print axioms Xinghan.Plane.Frontier.cubeTotal.nonneg
#print axioms Xinghan.Plane.Frontier.markCube.floor
#print axioms Xinghan.Plane.Frontier.posShade.no_edge
#print axioms Xinghan.Plane.Frontier.markCube.forced
#print axioms Xinghan.Plane.Frontier.uncovered.mem
#print axioms Xinghan.Plane.Frontier.uncovered.bad
#print axioms Xinghan.Plane.Frontier.uncovered.none
#print axioms Xinghan.Plane.Frontier.uncovered.symm
#print axioms Xinghan.Plane.Frontier.uncovered.mix
#print axioms Xinghan.Plane.Frontier.cutBound.one_left
#print axioms Xinghan.Plane.Frontier.fuse.pair
#print axioms Xinghan.Plane.Frontier.arcPorts.identical
#print axioms Xinghan.Plane.Frontier.CriticalNet.one_bad
#print axioms Xinghan.Plane.Frontier.interiorCut.mem
#print axioms Xinghan.Plane.Frontier.cutRepair.sits
#print axioms Xinghan.Plane.Frontier.MaximalNet.cut_repair
#print axioms Xinghan.Plane.Frontier.interiorCut.difference
#print axioms Xinghan.Plane.Frontier.uncovered.change
#print axioms Xinghan.Plane.Frontier.cutRepair.move
#print axioms Xinghan.Plane.Frontier.cutRepair.finish
#print axioms Xinghan.Plane.Frontier.cutRepair.no_single
#print axioms Xinghan.Plane.Frontier.MaximalNet.unavoidable
#print axioms Xinghan.Plane.Frontier.cutOnSide.test
#print axioms Xinghan.Plane.Frontier.cutRepair.side
#print axioms Xinghan.Plane.Frontier.orientCut.same
#print axioms Xinghan.Plane.Frontier.edgeEnds.smaller
#print axioms Xinghan.Plane.Frontier.shadeTips.budget
#print axioms Xinghan.Plane.Frontier.MaximalNet.site
#print axioms Xinghan.Plane.Frontier.CutSite.names_after
#print axioms Xinghan.Plane.Frontier.shadeTips.contract
#print axioms Xinghan.Plane.Frontier.shadeTips.size
#print axioms Xinghan.Plane.Frontier.shadeTips.loss
#print axioms Xinghan.Plane.Frontier.aroundPair.mem
#print axioms Xinghan.Plane.Frontier.aroundPair.two
#print axioms Xinghan.Plane.Frontier.cutMaxOn.opposite
#print axioms Xinghan.Plane.Frontier.shadeTips.flat
#print axioms Xinghan.Plane.Frontier.fillBit.value
#print axioms Xinghan.Plane.Frontier.fillBit.on
#print axioms Xinghan.Plane.Frontier.singleError.restrict
#print axioms Xinghan.Plane.Frontier.uncovered.lift
#print axioms Xinghan.Plane.Frontier.singleError.carries_at
#print axioms Xinghan.Plane.Frontier.first_after_switch
#print axioms Xinghan.Plane.Frontier.singleError.put
#print axioms Xinghan.Plane.Frontier.singleError.control
#print axioms Xinghan.Plane.Frontier.cutMaxOn.bit
#print axioms Xinghan.Plane.Frontier.singleError.reach
#print axioms Xinghan.Plane.Frontier.MaximalNet.two_cuts
#print axioms Xinghan.Plane.Frontier.topPair.mem
#print axioms Xinghan.Plane.Frontier.missedOnly.mem
#print axioms Xinghan.Plane.Frontier.fixedRows.mem
#print axioms Xinghan.Plane.Frontier.MaximalNet.chosen
#print axioms Xinghan.Plane.Frontier.shadeMix.cancel
#print axioms Xinghan.Plane.Frontier.fixedRows.diff
#print axioms Xinghan.Plane.Frontier.fixedRows.keep
#print axioms Xinghan.Plane.Frontier.missedOnly.card
#print axioms Xinghan.Plane.Frontier.hingeBits.step
#print axioms Xinghan.Plane.Frontier.hingeBits.slide
#print axioms Xinghan.Plane.Frontier.shadeMix.swap_mid
#print axioms Xinghan.Plane.Frontier.missedOnly.slide
#print axioms Xinghan.Plane.Frontier.hingeSlice.card_le
#print axioms Xinghan.Plane.Frontier.hingeSlice.four
#print axioms Xinghan.Plane.Frontier.hingeBits.hit
#print axioms Xinghan.Plane.Frontier.hingeBits.top
#print axioms Xinghan.Plane.Frontier.hingeSlice.full
#print axioms Xinghan.Plane.Frontier.hingeSlice.best
#print axioms Xinghan.Plane.Frontier.MaximalNet.equal_four
#print axioms Xinghan.Plane.Frontier.MaximalNet.equal_choices
#print axioms Xinghan.Plane.Frontier.reachBit.yes
#print axioms Xinghan.Plane.Frontier.reachBit.no
#print axioms Xinghan.Plane.Frontier.reachBit.start
#print axioms Xinghan.Plane.Frontier.reachBit.stay
#print axioms Xinghan.Plane.Frontier.reachBit.off
#print axioms Xinghan.Plane.Frontier.reachBit.same
#print axioms Xinghan.Plane.Frontier.branchBit.return_edge
#print axioms Xinghan.Plane.Frontier.branchBit.at_root
#print axioms Xinghan.Plane.Frontier.branchBit.split
#print axioms Xinghan.Plane.Frontier.branchBit.one
#print axioms Xinghan.Plane.Frontier.cutRepair.across
#print axioms Xinghan.Plane.Frontier.flankRow.fixed
#print axioms Xinghan.Plane.Frontier.joinedAcross.back
#print axioms Xinghan.Plane.Frontier.missedOnly.flank
#print axioms Xinghan.Plane.Frontier.hingeSlice.unlinked
#print axioms Xinghan.Plane.Frontier.CutSite.different
#print axioms Xinghan.Plane.Frontier.CutSite.quarter
#print axioms Xinghan.Plane.Frontier.fixedRows.along
#print axioms Xinghan.Plane.Frontier.missedOnly.lock
#print axioms Xinghan.Plane.Frontier.missedOnly.mix
#print axioms Xinghan.Plane.Frontier.hingeSlice.half
#print axioms Xinghan.Plane.Frontier.CutSite.other
#print axioms Xinghan.Plane.Frontier.CutSite.tilt
#print axioms Xinghan.Plane.Frontier.CutSite.finish
#print axioms Xinghan.Plane.Frontier.triPin.left
#print axioms Xinghan.Plane.Frontier.triPin.right
#print axioms Xinghan.Plane.Frontier.triMass.left
#print axioms Xinghan.Plane.Frontier.triPin.double
#print axioms Xinghan.Plane.Frontier.triPin.cancel
#print axioms Xinghan.Plane.Frontier.triMass.pair
#print axioms Xinghan.Plane.Frontier.triMass.repeat
#print axioms Xinghan.Plane.Frontier.triMass.union
#print axioms Xinghan.Plane.Frontier.triPin.full
#print axioms Xinghan.Plane.Frontier.triMass.full
#print axioms Xinghan.Plane.Frontier.triMass.outside
#print axioms Xinghan.Plane.Frontier.triMass.single
#print axioms Xinghan.Plane.Frontier.nearShore.mem
#print axioms Xinghan.Plane.Frontier.farShore.mem
#print axioms Xinghan.Plane.Frontier.nearShore.apart
#print axioms Xinghan.Plane.Frontier.farShore.boundary
#print axioms Xinghan.Plane.Frontier.farShore.unique
#print axioms Xinghan.Plane.Frontier.pairedLinks.dual
#print axioms Xinghan.Plane.Frontier.interiorCut.unique_cross
#print axioms Xinghan.Plane.Frontier.pairedLinks.join
#print axioms Xinghan.Plane.Frontier.CutSite.exact_test
#print axioms Xinghan.Plane.Frontier.CutSite.consistent
#print axioms Xinghan.Plane.Frontier.cutWall.mem
#print axioms Xinghan.Plane.Frontier.cutWall.gap
#print axioms Xinghan.Plane.Frontier.cutWall.bit
#print axioms Xinghan.Plane.Frontier.cutWall.total
#print axioms Xinghan.Plane.Frontier.maximalBits.wall
#print axioms Xinghan.Plane.Frontier.maximalBits.not_twice
#print axioms Xinghan.Plane.Frontier.cutWall.restrict
#print axioms Xinghan.Plane.Frontier.cutWall.partition
#print axioms Xinghan.Plane.Frontier.cutWall.one
#print axioms Xinghan.Plane.Frontier.uncovered.flip
#print axioms Xinghan.Plane.Frontier.cutRepair.odd_wall
#print axioms Xinghan.Plane.Frontier.fieldVote.symm
#print axioms Xinghan.Plane.Frontier.fieldVote.mix
#print axioms Xinghan.Plane.Frontier.fieldVote.three
#print axioms Xinghan.Plane.Frontier.fieldVote.total
#print axioms Xinghan.Plane.Frontier.fieldVote.second
#print axioms Xinghan.Plane.Frontier.fieldVote.third
#print axioms Xinghan.Plane.Frontier.wallErrors.flip
#print axioms Xinghan.Plane.Frontier.wallErrors.single
#print axioms Xinghan.Plane.Frontier.cutWall.votes
#print axioms Xinghan.Plane.Frontier.loneChoice.flip
#print axioms Xinghan.Plane.Frontier.wallErrors.count
#print axioms Xinghan.Plane.Frontier.loneChoice.max
#print axioms Xinghan.Plane.Frontier.loneSet.mem
#print axioms Xinghan.Plane.Frontier.cutWall.sum
#print axioms Xinghan.Plane.Frontier.cutWall.detect
#print axioms Xinghan.Plane.Frontier.cutWall.exists_lone
#print axioms Xinghan.Plane.Frontier.cutWall.agree
#print axioms Xinghan.Plane.Frontier.fixedRows.path
#print axioms Xinghan.Plane.Frontier.fixedRows.power
#print axioms Xinghan.Plane.Frontier.cutWall.power
#print axioms Xinghan.Plane.Frontier.cutWall.hub
#print axioms Xinghan.Plane.Frontier.cutWall.other
#print axioms Xinghan.Plane.Frontier.cutWall.named
#print axioms Xinghan.Plane.Frontier.cutWall.spoke
#print axioms Xinghan.Plane.Frontier.cutWall.star
#print axioms Xinghan.Plane.Frontier.arcPorts.wall_count
#print axioms Xinghan.Plane.Frontier.arcPorts.wall_test
#print axioms Xinghan.Plane.Frontier.five_wall_iff
#print axioms Xinghan.Plane.Frontier.real_plane_of_five_walls
#print axioms Xinghan.Plane.Frontier.shadeCount.parity
#print axioms Xinghan.Plane.Frontier.maximalBits.even
#print axioms Xinghan.Plane.Frontier.fixedRows.valid
#print axioms Xinghan.Plane.Frontier.parityPile.mem
#print axioms Xinghan.Plane.Frontier.missedOnly.cost
#print axioms Xinghan.Plane.Frontier.missedOnly.other
#print axioms Xinghan.Plane.Frontier.topPair.alternate
#print axioms Xinghan.Plane.Frontier.parityPile.top
#print axioms Xinghan.Plane.Frontier.missedOnly.shift
#print axioms Xinghan.Plane.Frontier.parityPile.half
#print axioms Xinghan.Plane.Frontier.parityPile.same
#print axioms Xinghan.Plane.Frontier.parityPile.whole
#print axioms Xinghan.Plane.Frontier.allEven.ratio
#print axioms Xinghan.Plane.Frontier.allEven.four
#print axioms Xinghan.Plane.Frontier.CutSite.even_test
#print axioms Xinghan.Plane.Frontier.CutSite.even_path
#print axioms Xinghan.Plane.Frontier.regionFlip.fixed
#print axioms Xinghan.Plane.Frontier.regionUnion.step
#print axioms Xinghan.Plane.Frontier.regionUnion.even
#print axioms Xinghan.Plane.Frontier.allEven.regions
#print axioms Xinghan.Plane.Frontier.CutSite.component_test
#print axioms Xinghan.Plane.Frontier.MaximalNet.odd_component
#print axioms Xinghan.Plane.Frontier.FlatPrint.live
#print axioms Xinghan.Plane.Frontier.FlatPrint.face
#print axioms Xinghan.Plane.Frontier.FlatPrint.back
#print axioms Xinghan.Plane.Frontier.FlatPrint.link
#print axioms Xinghan.Plane.Frontier.FlatPrint.sum
#print axioms Xinghan.Plane.Frontier.arcPorts.both
#print axioms Xinghan.Plane.Frontier.FlatPrint.both
#print axioms Xinghan.Plane.Frontier.FlatPrint.size
#print axioms Xinghan.Plane.Frontier.cardBit.diff
#print axioms Xinghan.Plane.Frontier.cardBit.one
#print axioms Xinghan.Plane.Frontier.FlatPrint.cut
#print axioms Xinghan.Plane.Frontier.FlatPrint.parity
#print axioms Xinghan.Plane.Frontier.FlatPrint.same
#print axioms Xinghan.Plane.Frontier.FlatPrint.down
#print axioms Xinghan.Plane.Frontier.FlatPrint.hit
#print axioms Xinghan.Plane.Frontier.FlatPrint.bond
#print axioms Xinghan.Plane.Frontier.FlatPrint.test
#print axioms Xinghan.Plane.Frontier.FlatPrint.quiet
#print axioms Xinghan.Plane.Frontier.flatMark.swap
#print axioms Xinghan.Plane.Frontier.FlatPrint.count
#print axioms Xinghan.Plane.Frontier.flatMark.nonempty
#print axioms Xinghan.Plane.Frontier.flatMark.one
#print axioms Xinghan.Plane.Frontier.FlatPrint.slack_nn
#print axioms Xinghan.Plane.Frontier.FlatPrint.slack_zero
#print axioms Xinghan.Plane.Frontier.FlatPrint.perfect
#print axioms Xinghan.Plane.Frontier.FlatPrint.cover
#print axioms Xinghan.Plane.Frontier.auxSignal.positive
#print axioms Xinghan.Plane.Frontier.auxSignal.balanced
#print axioms Xinghan.Plane.Frontier.auxSignal.even
#print axioms Xinghan.Plane.Frontier.auxSignal.integral
#print axioms Xinghan.Plane.Frontier.FlatPrint.complete
#print axioms Xinghan.Plane.Frontier.FlatPrint.equivalent
#print axioms Xinghan.Plane.Frontier.FlatPrint.move_node
#print axioms Xinghan.Plane.Frontier.FlatPrint.two_step
#print axioms Xinghan.Plane.Frontier.FlatPrint.euler
#print axioms Xinghan.Plane.Frontier.trim_leaf_bound
#print axioms Xinghan.Plane.Frontier.FlatPrint.dense
#print axioms Xinghan.Plane.Frontier.nodeBundle.three
#print axioms Xinghan.Plane.Frontier.nodeBundle.exactly
#print axioms Xinghan.Plane.Frontier.FlatPrint.cubic
#print axioms Xinghan.Plane.Frontier.arcPorts.first_bit
#print axioms Xinghan.Plane.Frontier.arcPorts.components
#print axioms Xinghan.Plane.Frontier.rowSolutions.mem
#print axioms Xinghan.Plane.Frontier.rowSolutions.count
#print axioms Xinghan.Plane.Frontier.rowSolutions.power
#print axioms Xinghan.Plane.Frontier.cleanCuts.mem
#print axioms Xinghan.Plane.Frontier.arcPorts.clean
#print axioms Xinghan.Plane.Frontier.arcPorts.total_rows
#print axioms Xinghan.Plane.Frontier.arcPorts.clean_test
#print axioms Xinghan.Plane.Frontier.even_region_iff
#print axioms Xinghan.Plane.Frontier.real_plane_of_even_regions
#print axioms Xinghan.Plane.Frontier.cutSign.mix
#print axioms Xinghan.Plane.Frontier.fixedRows.mix
#print axioms Xinghan.Plane.Frontier.switchSum.vanish
#print axioms Xinghan.Plane.Frontier.switchSum.value
#print axioms Xinghan.Plane.Frontier.switchSum.nonnegative
#print axioms Xinghan.Plane.Frontier.evenTrace.total
#print axioms Xinghan.Plane.Frontier.evenTrace.positive
#print axioms Xinghan.Plane.Frontier.arcPorts.trace
#print axioms Xinghan.Plane.Frontier.fixedRows.wall
#print axioms Xinghan.Plane.Frontier.evenTrace.flow
#print axioms Xinghan.Plane.Frontier.fixedRows.complement
#print axioms Xinghan.Plane.Frontier.fixedRows.paired
#print axioms Xinghan.Plane.Frontier.fixedRows.size
#print axioms Xinghan.Plane.Frontier.loopSlice.flip
#print axioms Xinghan.Plane.Frontier.loopMass.symm
#print axioms Xinghan.Plane.Frontier.loopValue.split
#print axioms Xinghan.Plane.Frontier.loopValue.minus
#print axioms Xinghan.Plane.Frontier.arcPorts.loop_minus
#print axioms Xinghan.Plane.Frontier.arcPorts.loop_cube
#print axioms Xinghan.Plane.Frontier.loop_minus_iff
#print axioms Xinghan.Plane.Frontier.real_plane_of_loop_minus
#print axioms Xinghan.Plane.Frontier.UnitStream.lower
#print axioms Xinghan.Plane.Frontier.UnitStream.send
#print axioms Xinghan.Plane.Frontier.sendOne.balance
#print axioms Xinghan.Plane.Frontier.sendOne.off
#print axioms Xinghan.Plane.Frontier.canSend.stay
#print axioms Xinghan.Plane.Frontier.canSend.widen
#print axioms Xinghan.Plane.Frontier.canSend.grow
#print axioms Xinghan.Plane.Frontier.reachesFrom.maximal
#print axioms Xinghan.Plane.Frontier.reachesFrom.source
#print axioms Xinghan.Plane.Frontier.reachesFrom.full
#print axioms Xinghan.Plane.Frontier.missedDemand.nonneg
#print axioms Xinghan.Plane.Frontier.bestDemand.exists_best
#print axioms Xinghan.Plane.Frontier.unitAt.sum
#print axioms Xinghan.Plane.Frontier.bestDemand.no_sink
#print axioms Xinghan.Plane.Frontier.bestDemand.inside
#print axioms Xinghan.Plane.Frontier.bestDemand.slack
#print axioms Xinghan.Plane.Frontier.missedDemand.ge
#print axioms Xinghan.Plane.Frontier.UnitStream.cross_sum
#print axioms Xinghan.Plane.Frontier.UnitStream.lower_cut
#print axioms Xinghan.Plane.Frontier.bestDemand.upper_cut
#print axioms Xinghan.Plane.Frontier.stream_minimax
#print axioms Xinghan.Plane.Frontier.wholeLoad.univ
#print axioms Xinghan.Plane.Frontier.UnitStream.total
#print axioms Xinghan.Plane.Frontier.missedDemand.zero
#print axioms Xinghan.Plane.Frontier.fitsCuts.iff
#print axioms Xinghan.Plane.Frontier.sameEnds.both
#print axioms Xinghan.Plane.Frontier.sameEnds.move
#print axioms Xinghan.Plane.Frontier.sourceAt.face
#print axioms Xinghan.Plane.Frontier.sameEnds.parity
#print axioms Xinghan.Plane.Frontier.sameEnds.label
#print axioms Xinghan.Plane.Frontier.pairDrive.bounded
#print axioms Xinghan.Plane.Frontier.pairDrive.exact
#print axioms Xinghan.Plane.Frontier.divergence.flag
#print axioms Xinghan.Plane.Frontier.quietEdge.sum
#print axioms Xinghan.Plane.Frontier.UnitStream.triple
#print axioms Xinghan.Plane.Frontier.UnitStream.perfect
#print axioms Xinghan.Plane.Frontier.UnitStream.contains
#print axioms Xinghan.Plane.Frontier.signLoad.fixed
#print axioms Xinghan.Plane.Frontier.signLoad.exists_sign
#print axioms Xinghan.Plane.Frontier.signed_cut_iff
#print axioms Xinghan.Plane.Frontier.real_plane_of_signed_cuts
#print axioms Xinghan.Plane.Frontier.UnitStream.reserve
#print axioms Xinghan.Plane.Frontier.UnitStream.reserve_nn
#print axioms Xinghan.Plane.Frontier.UnitStream.reserve_zero
#print axioms Xinghan.Plane.Frontier.insideMark.bounds
#print axioms Xinghan.Plane.Frontier.wholeLoad.unit
#print axioms Xinghan.Plane.Frontier.wholeLoad.linear
#print axioms Xinghan.Plane.Frontier.shortByOne.total
#print axioms Xinghan.Plane.Frontier.shortByOne.defect
#print axioms Xinghan.Plane.Frontier.shortByOne.upper
#print axioms Xinghan.Plane.Frontier.shortByOne.block
#print axioms Xinghan.Plane.Frontier.shortByOne.pass
#print axioms Xinghan.Plane.Frontier.shortByOne.full
#print axioms Xinghan.Plane.Frontier.shortByOne.minimum
#print axioms Xinghan.Plane.Frontier.oneBarrier.nested
#print axioms Xinghan.Plane.Frontier.oneBarrier.ends
#print axioms Xinghan.Plane.Frontier.turnPair.load
#print axioms Xinghan.Plane.Frontier.turnPair.total
#print axioms Xinghan.Plane.Frontier.turnPair.defect
#print axioms Xinghan.Plane.Frontier.turnPair.test
#print axioms Xinghan.Plane.Frontier.shortByOne.reverse
#print axioms Xinghan.Plane.Frontier.shortByOne.exchange
#print axioms Xinghan.Plane.Frontier.restCap.edge_le
#print axioms Xinghan.Plane.Frontier.restCap.single
#print axioms Xinghan.Plane.Frontier.shortByOne.returning
#print axioms Xinghan.Plane.Frontier.oneBarrier.only
#print axioms Xinghan.Plane.Frontier.oneOff.two
#print axioms Xinghan.Plane.Frontier.openPairFlow.lo
#print axioms Xinghan.Plane.Frontier.openPairFlow.plug
#print axioms Xinghan.Plane.Frontier.hueStep.back
#print axioms Xinghan.Plane.Frontier.hueStep.upper
#print axioms Xinghan.Plane.Frontier.hueStep.dead
#print axioms Xinghan.Plane.Frontier.hueStep.live
#print axioms Xinghan.Plane.Frontier.FlatPrint.stream
#print axioms Xinghan.Plane.Frontier.FlatPrint.corner
#print axioms Xinghan.Plane.Frontier.FlatPrint.other
#print axioms Xinghan.Plane.Frontier.FlatPrint.split_site
#print axioms Xinghan.Plane.Frontier.FlatPrint.read_flow
#print axioms Xinghan.Plane.Frontier.FlatPrint.zero
#print axioms Xinghan.Plane.Frontier.FlatPrint.steady
#print axioms Xinghan.Plane.Frontier.FlatPrint.open_pair
#print axioms Xinghan.Plane.Frontier.FlatPrint.clipped
#print axioms Xinghan.Plane.Frontier.FlatPrint.single
#print axioms Xinghan.Plane.Frontier.FlatPrint.excluded
#print axioms Xinghan.Plane.Frontier.FlatPrint.near
#print axioms Xinghan.Plane.Frontier.FlatPrint.two_cuts
#print axioms Xinghan.Plane.Frontier.FlatPrint.one_loss
#print axioms Xinghan.Plane.Frontier.FlatPrint.no_bridge
#print axioms Xinghan.Plane.Frontier.FlatPrint.all_near
#print axioms Xinghan.Plane.Frontier.near_every_iff
#print axioms Xinghan.Plane.Frontier.real_plane_of_near_every
#print axioms Xinghan.Plane.Frontier.oneOff.target
#print axioms Xinghan.Plane.Frontier.sendOne.anti
#print axioms Xinghan.Plane.Frontier.oneOff.spike
#print axioms Xinghan.Plane.Frontier.oneOff.tops
#print axioms Xinghan.Plane.Frontier.crestOrder.same
#print axioms Xinghan.Plane.Frontier.crestOrder.along
#print axioms Xinghan.Plane.Frontier.crestOrder.no_loop
#print axioms Xinghan.Plane.Frontier.oneOff.potential
#print axioms Xinghan.Plane.Frontier.oneOff.descend
#print axioms Xinghan.Plane.Frontier.crestHeight.bounds
#print axioms Xinghan.Plane.Frontier.crestHeight.along
#print axioms Xinghan.Plane.Frontier.crestHeight.mono
#print axioms Xinghan.Plane.Frontier.crestHeight.drop
#print axioms Xinghan.Plane.Frontier.ridgeShift.anti
#print axioms Xinghan.Plane.Frontier.crestOrder.previous
#print axioms Xinghan.Plane.Frontier.ridgeShift.load
#print axioms Xinghan.Plane.Frontier.ridgeShift.bounded
#print axioms Xinghan.Plane.Frontier.oneOff.repair
#print axioms Xinghan.Plane.Frontier.oneOff.dual
#print axioms Xinghan.Plane.Frontier.crestLoop.trim
#print axioms Xinghan.Plane.Frontier.openPairFlow.crest
#print axioms Xinghan.Plane.Frontier.priorHue.iff
#print axioms Xinghan.Plane.Frontier.priorHue.period
#print axioms Xinghan.Plane.Frontier.FlatPrint.label
#print axioms Xinghan.Plane.Frontier.FlatPrint.follow
#print axioms Xinghan.Plane.Frontier.FlatPrint.lift_follow
#print axioms Xinghan.Plane.Frontier.FlatPrint.crest
#print axioms Xinghan.Plane.Frontier.FlatPrint.solo
#print axioms Xinghan.Plane.Frontier.soloPaint.rev
#print axioms Xinghan.Plane.Frontier.soloPaint.rename
#print axioms Xinghan.Plane.Frontier.FlatPrint.cyclic_iff
#print axioms Xinghan.Plane.Frontier.FlatPrint.sign_cycle
#print axioms Xinghan.Plane.Frontier.FlatPrint.match_cycle
#print axioms Xinghan.Plane.Frontier.keepsArcs.path
#print axioms Xinghan.Plane.Frontier.keepsArcs.reachable
#print axioms Xinghan.Plane.Frontier.copyOn.in_set
#print axioms Xinghan.Plane.Frontier.copyOn.out_set
#print axioms Xinghan.Plane.Frontier.copyOn.fault
#print axioms Xinghan.Plane.Frontier.copyOn.success
#print axioms Xinghan.Plane.Frontier.copyOn.choice
#print axioms Xinghan.Plane.Frontier.twinChoice.closed
#print axioms Xinghan.Plane.Frontier.twinChoice.breaks
#print axioms Xinghan.Plane.Frontier.soloPaint.start
#print axioms Xinghan.Plane.Frontier.twinChoice.iff
#print axioms Xinghan.Plane.Frontier.CriticalNet.all_arcs
#print axioms Xinghan.Plane.Frontier.forceArc.back
#print axioms Xinghan.Plane.Frontier.forceArc.reverse
#print axioms Xinghan.Plane.Frontier.CriticalNet.every_step
#print axioms Xinghan.Plane.Frontier.copyOn.transfer
#print axioms Xinghan.Plane.Frontier.soloPaint.four_period
#print axioms Xinghan.Plane.Frontier.edits.mem
#print axioms Xinghan.Plane.Frontier.edits.swap
#print axioms Xinghan.Plane.Frontier.edits.keep
#print axioms Xinghan.Plane.Frontier.edits.unchanged
#print axioms Xinghan.Plane.Frontier.closestSolo.obtain_pair
#print axioms Xinghan.Plane.Frontier.closestSolo.swap
#print axioms Xinghan.Plane.Frontier.closestSolo.cover
#print axioms Xinghan.Plane.Frontier.closestSolo.through
#print axioms Xinghan.Plane.Frontier.soloPaint.mark
#print axioms Xinghan.Plane.Frontier.soloPaint.force_inside
#print axioms Xinghan.Plane.Frontier.closestSolo.exact_region
#print axioms Xinghan.Plane.Frontier.closestSolo.strong
#print axioms Xinghan.Plane.Frontier.closestSolo.no_arcs_out
#print axioms Xinghan.Plane.Frontier.soloPaint.join
#print axioms Xinghan.Plane.Frontier.gains.mem
#print axioms Xinghan.Plane.Frontier.gains.localize
#print axioms Xinghan.Plane.Frontier.gains.reverse
#print axioms Xinghan.Plane.Frontier.gains.count
#print axioms Xinghan.Plane.Frontier.closestSolo.cost
#print axioms Xinghan.Plane.Frontier.closestSolo.path_cost
#print axioms Xinghan.Plane.Frontier.reserve_by_closure
#print axioms Xinghan.Plane.Frontier.closestSolo.reserve
#print axioms Xinghan.Plane.Frontier.closestSolo.cycles
#print axioms Xinghan.Plane.Frontier.rimCycleOK.unique_colour
#print axioms Xinghan.Plane.Frontier.echoPaint.solo
#print axioms Xinghan.Plane.Frontier.echoPaint.choices
#print axioms Xinghan.Plane.Frontier.FullFan.lone
#print axioms Xinghan.Plane.Frontier.FullFan.single_gap
#print axioms Xinghan.Plane.Frontier.freeSpoke.colour
#print axioms Xinghan.Plane.Frontier.FullFan.splice_iff
#print axioms Xinghan.Plane.Frontier.splice_iff
#print axioms Xinghan.Plane.Frontier.real_plane_of_splice
#print axioms Xinghan.Plane.Frontier.edits.rename
#print axioms Xinghan.Plane.Frontier.closestSolo.other
#print axioms Xinghan.Plane.Frontier.soloPaint.alternate
#print axioms Xinghan.Plane.Frontier.closestSolo.reserve_other
#print axioms Xinghan.Plane.Frontier.closestSolo.pay_cycle
#print axioms Xinghan.Plane.Frontier.gains.departure
#print axioms Xinghan.Plane.Frontier.gains.no_jump
#print axioms Xinghan.Plane.Frontier.turn_one_hue
#print axioms Xinghan.Plane.Frontier.closestSolo.to_agreement
#print axioms Xinghan.Plane.Frontier.closestSolo.detour
#print axioms Xinghan.Plane.Frontier.gridPick.row
#print axioms Xinghan.Plane.Frontier.gridPick.col
#print axioms Xinghan.Plane.Frontier.gridPick.proper
#print axioms Xinghan.Plane.Frontier.gridPick.member
#print axioms Xinghan.Plane.Frontier.assign_pixels
#print axioms Xinghan.Plane.Frontier.gridPick.colour
#print axioms Xinghan.Plane.Frontier.gridOrbit.mem
#print axioms Xinghan.Plane.Frontier.gridOrbit.outside
#print axioms Xinghan.Plane.Frontier.gridOrbit.anchor
#print axioms Xinghan.Plane.Frontier.gridOrbit.small
#print axioms Xinghan.Plane.Frontier.gridOrbit.tall
#print axioms Xinghan.Plane.Frontier.gridOrbit.lift
#print axioms Xinghan.Plane.Frontier.gridMatch.exists_match
#print axioms Xinghan.Plane.Frontier.closestSolo.block_at
#print axioms Xinghan.Plane.Frontier.closestSolo.some_moved
#print axioms Xinghan.Plane.Frontier.hue_outside_three
#print axioms Xinghan.Plane.Frontier.gridMatch.avoid
#print axioms Xinghan.Plane.Frontier.adjust_away
#print axioms Xinghan.Plane.Frontier.closestSolo.other_fixed
#print axioms Xinghan.Plane.Frontier.closestSolo.two_colours
#print axioms Xinghan.Plane.Frontier.closestSolo.away_marks
#print axioms Xinghan.Plane.Frontier.gridPick.left
#print axioms Xinghan.Plane.Frontier.gridPick.right
#print axioms Xinghan.Plane.Frontier.gridPick.isolate
#print axioms Xinghan.Plane.Frontier.gridMatch.of_no_isolated
#print axioms Xinghan.Plane.Frontier.isolatedPair.blocks_match
#print axioms Xinghan.Plane.Frontier.isolatedPair.iff
#print axioms Xinghan.Plane.Frontier.isolatedPair.ring
#print axioms Xinghan.Plane.Frontier.hue_in_four
#print axioms Xinghan.Plane.Frontier.isolatedPair.seen
#print axioms Xinghan.Plane.Frontier.nearTriangle.no_isolated
#print axioms Xinghan.Plane.Frontier.nearTriangle.always
#print axioms Xinghan.Plane.Frontier.edgeFree.out
#print axioms Xinghan.Plane.Frontier.edgeFree.separate
#print axioms Xinghan.Plane.Frontier.edgeFree.cut
#print axioms Xinghan.Plane.Frontier.fanFrame.of_maximal
#print axioms Xinghan.Plane.Frontier.edgeFree.small
#print axioms Xinghan.Plane.Frontier.huePile.mem
#print axioms Xinghan.Plane.Frontier.soloPaint.hub_free
#print axioms Xinghan.Plane.Frontier.closestSolo.swap_bound
#print axioms Xinghan.Plane.Frontier.huePile.partition
#print axioms Xinghan.Plane.Frontier.closestSolo.three_swaps
#print axioms Xinghan.Plane.Frontier.fixedNodes.mem
#print axioms Xinghan.Plane.Frontier.closestSolo.many_fixed
#print axioms Xinghan.Plane.Frontier.closestSolo.fixed_edge
#print axioms Xinghan.Plane.Frontier.respectsFixed.swap
#print axioms Xinghan.Plane.Frontier.closestSolo.rigid
#print axioms Xinghan.Plane.Frontier.closestSolo.decode
#print axioms Xinghan.Plane.Frontier.soloPaint.fixed_ne
#print axioms Xinghan.Plane.Frontier.closestSolo.third
#print axioms Xinghan.Plane.Frontier.fillsTriangles.star
#print axioms Xinghan.Plane.Frontier.fillsTriangles.all
#print axioms Xinghan.Plane.Frontier.closestSolo.no_third
#print axioms Xinghan.Plane.Frontier.closestSolo.exact_marks
#print axioms Xinghan.Plane.Frontier.respectsFixed.subset
#print axioms Xinghan.Plane.Frontier.closestSolo.reselect
#print axioms Xinghan.Plane.Frontier.closestSolo.recover
#print axioms Xinghan.Plane.Frontier.closestSolo.first_spot
#print axioms Xinghan.Plane.Frontier.soloPaint.near_fixed
#print axioms Xinghan.Plane.Frontier.borderSpot.two
#print axioms Xinghan.Plane.Frontier.borderSpot.read
#print axioms Xinghan.Plane.Frontier.borderSpot.both_ways
#print axioms Xinghan.Plane.Frontier.unshared.keep
#print axioms Xinghan.Plane.Frontier.closestSolo.absent
#print axioms Xinghan.Plane.Frontier.closestSolo.force_swap
#print axioms Xinghan.Plane.Frontier.twoOutside.rigid
#print axioms Xinghan.Plane.Frontier.unshared.acted
#print axioms Xinghan.Plane.Frontier.closestSolo.outside
#print axioms Xinghan.Plane.Frontier.closestSolo.inside
#print axioms Xinghan.Plane.Frontier.closestSolo.binary_fill
#print axioms Xinghan.Plane.Frontier.closestSolo.exchange
#print axioms Xinghan.Plane.Frontier.twoOutside.of_misses
#print axioms Xinghan.Plane.Frontier.closestSolo.exterior_iff
#print axioms Xinghan.Plane.Frontier.closestSolo.two_fills
#print axioms Xinghan.Plane.Frontier.closestSolo.third_outside
#print axioms Xinghan.Plane.Frontier.isolatedPair.flip
#print axioms Xinghan.Plane.Frontier.nearStrip.parity
#print axioms Xinghan.Plane.Frontier.nearStrip.pairs
#print axioms Xinghan.Plane.Frontier.nearStrip.odd
#print axioms Xinghan.Plane.Frontier.rimOffset.val
#print axioms Xinghan.Plane.Frontier.rimOffset.zero
#print axioms Xinghan.Plane.Frontier.rimOffset.last
#print axioms Xinghan.Plane.Frontier.rimOffset.separate
#print axioms Xinghan.Plane.Frontier.ApexRim.circle_step
#print axioms Xinghan.Plane.Frontier.FullFan.around
#print axioms Xinghan.Plane.Frontier.nearStrip.other_side
#print axioms Xinghan.Plane.Frontier.twoCorners.of_critical
#print axioms Xinghan.Plane.Frontier.isolatedPair.side_lengths
#print axioms Xinghan.Plane.Frontier.isolatedPair.degree_parity
#print axioms Xinghan.Plane.Frontier.gridMatch.mixed_parity
#print axioms Xinghan.Plane.Frontier.closestSolo.both
#print axioms Xinghan.Plane.Frontier.closestSolo.both_cost
#print axioms Xinghan.Plane.Frontier.pairedMask.mirror
#print axioms Xinghan.Plane.Frontier.recolourOn.in_set
#print axioms Xinghan.Plane.Frontier.recolourOn.out_set
#print axioms Xinghan.Plane.Frontier.keepsArcs.switch_ne
#print axioms Xinghan.Plane.Frontier.soloPaint.switch
#print axioms Xinghan.Plane.Frontier.pairedMask.distinct
#print axioms Xinghan.Plane.Frontier.closestSolo.balance
#print axioms Xinghan.Plane.Frontier.paySites.mem
#print axioms Xinghan.Plane.Frontier.paySites.swap
#print axioms Xinghan.Plane.Frontier.winSites.mem
#print axioms Xinghan.Plane.Frontier.paySites.identity
#print axioms Xinghan.Plane.Frontier.winSites.identity
#print axioms Xinghan.Plane.Frontier.closestSolo.charge
#print axioms Xinghan.Plane.Frontier.closestSolo.cut_bound
#print axioms Xinghan.Plane.Frontier.closestSolo.synchronize
#print axioms Xinghan.Plane.Frontier.obeys.walk
#print axioms Xinghan.Plane.Frontier.obeys.reach
#print axioms Xinghan.Plane.Frontier.sheetArc.mask
#print axioms Xinghan.Plane.Frontier.sheetArc.sync
#print axioms Xinghan.Plane.Frontier.closestSolo.barrier
#print axioms Xinghan.Plane.Frontier.closestSolo.cross
#print axioms Xinghan.Plane.Frontier.closestSolo.cross_full
#print axioms Xinghan.Plane.Frontier.closestSolo.cross_no_ties
#print axioms Xinghan.Plane.Frontier.closestSolo.cross_many
#print axioms Xinghan.Plane.Frontier.readyAt.mem
#print axioms Xinghan.Plane.Frontier.reachedAt.mem
#print axioms Xinghan.Plane.Frontier.siteTest.cover
#print axioms Xinghan.Plane.Frontier.siteCover.test
#print axioms Xinghan.Plane.Frontier.siteCover.iff
#print axioms Xinghan.Plane.Frontier.bids.away
#print axioms Xinghan.Plane.Frontier.bids.one_way
#print axioms Xinghan.Plane.Frontier.launch.gate
#print axioms Xinghan.Plane.Frontier.receive.gate
#print axioms Xinghan.Plane.Frontier.bids.wins
#print axioms Xinghan.Plane.Frontier.splitRead.pays
#print axioms Xinghan.Plane.Frontier.card_by_exchange
#print axioms Xinghan.Plane.Frontier.closestSolo.routes
#print axioms Xinghan.Plane.Frontier.pairedMask.base
#print axioms Xinghan.Plane.Frontier.winSites.as_bids
#print axioms Xinghan.Plane.Frontier.winSites.routed
#print axioms Xinghan.Plane.Frontier.winSites.debit
#print axioms Xinghan.Plane.Frontier.exchange_by_card
#print axioms Xinghan.Plane.Frontier.routesWith.bound
#print axioms Xinghan.Plane.Frontier.routesAll.bound
#print axioms Xinghan.Plane.Frontier.switchBound.routes
#print axioms Xinghan.Plane.Frontier.routesAll.iff
#print axioms Xinghan.Plane.Frontier.closestSolo.all_routes
#print axioms Xinghan.Plane.Frontier.sheetArc.project
#print axioms Xinghan.Plane.Frontier.sheetArc.read_walk
#print axioms Xinghan.Plane.Frontier.closestSolo.period
#print axioms Xinghan.Plane.Frontier.layerLock.fixed
#print axioms Xinghan.Plane.Frontier.layerLock.or_colour
#print axioms Xinghan.Plane.Frontier.sheetArc.lift_left
#print axioms Xinghan.Plane.Frontier.sheetArc.lift_right
#print axioms Xinghan.Plane.Frontier.sheetArc.drop_one
#print axioms Xinghan.Plane.Frontier.sheetArc.drop_ties
#print axioms Xinghan.Plane.Frontier.routesWith.drop_ties
#print axioms Xinghan.Plane.Frontier.closestSolo.period_locked
#print axioms Xinghan.Plane.Frontier.Lap.divides
#print axioms Xinghan.Plane.Frontier.closestSolo.clock_or_colour
#print axioms Xinghan.Plane.Frontier.swap_lap
#print axioms Xinghan.Plane.Frontier.closestSolo.odd_walk
#print axioms Xinghan.Plane.Frontier.panelFill.old
#print axioms Xinghan.Plane.Frontier.refillPanel.inside
#print axioms Xinghan.Plane.Frontier.refillPanel.outside
#print axioms Xinghan.Plane.Frontier.panelFill.preserves
#print axioms Xinghan.Plane.Frontier.panelFill.refill
#print axioms Xinghan.Plane.Frontier.panelFill.distinct
#print axioms Xinghan.Plane.Frontier.jointPanel.mem
#print axioms Xinghan.Plane.Frontier.splitCost.mem
#print axioms Xinghan.Plane.Frontier.panelFill.off
#print axioms Xinghan.Plane.Frontier.panelFill.edits_on
#print axioms Xinghan.Plane.Frontier.panelFill.edits_off
#print axioms Xinghan.Plane.Frontier.panelFill.cancel
#print axioms Xinghan.Plane.Frontier.enoughSplits.old
#print axioms Xinghan.Plane.Frontier.closestSolo.panel_bound
#print axioms Xinghan.Plane.Frontier.closestSolo.split_lower
#print axioms Xinghan.Plane.Frontier.closestSolo.split_minimum
#print axioms Xinghan.Plane.Frontier.enoughSplits.none_iff
#print axioms Xinghan.Plane.Frontier.overlayColour.iff
#print axioms Xinghan.Plane.Frontier.closestSolo.from_overlay
#print axioms Xinghan.Plane.Frontier.closestSolo.drop_colour
#print axioms Xinghan.Plane.Frontier.closestSolo.retarget
#print axioms Xinghan.Plane.Frontier.panelFill.le
#print axioms Xinghan.Plane.Frontier.panelFill.update
#print axioms Xinghan.Plane.Frontier.closestSolo.move
#print axioms Xinghan.Plane.Frontier.closestSolo.leave
#print axioms Xinghan.Plane.Frontier.closestSolo.enter
#print axioms Xinghan.Plane.Frontier.panelFill.member
#print axioms Xinghan.Plane.Frontier.splitCost.boundary
#print axioms Xinghan.Plane.Frontier.panelFill.contacts
#print axioms Xinghan.Plane.Frontier.closestSolo.boundary
#print axioms Xinghan.Plane.Frontier.shutIn.all
#print axioms Xinghan.Plane.Frontier.closestSolo.split_contact
#print axioms Xinghan.Plane.Frontier.closestSolo.single_contact
#print axioms Xinghan.Plane.Frontier.closestSolo.triple_at
#print axioms Xinghan.Plane.Frontier.edgeBest.obtain_pair
#print axioms Xinghan.Plane.Frontier.edgeBest.fixed
#print axioms Xinghan.Plane.Frontier.edgeBest.mirror
#print axioms Xinghan.Plane.Frontier.edgeBest.panel
#print axioms Xinghan.Plane.Frontier.edgeBest.minimum
#print axioms Xinghan.Plane.Frontier.edgeBest.overlay
#print axioms Xinghan.Plane.Frontier.edgeBest.raw_bound
#print axioms Xinghan.Plane.Frontier.edgeBest.bound_locked
#print axioms Xinghan.Plane.Frontier.edgeBest.discount
#print axioms Xinghan.Plane.Frontier.freeBound.routes
#print axioms Xinghan.Plane.Frontier.freeRoutes.bound
#print axioms Xinghan.Plane.Frontier.freeBound.cut
#print axioms Xinghan.Plane.Frontier.freeBound.cross
#print axioms Xinghan.Plane.Frontier.edgeBest.routes
#print axioms Xinghan.Plane.Frontier.freeArc.spatial
#print axioms Xinghan.Plane.Frontier.freeArc.clock
#print axioms Xinghan.Plane.Frontier.freeBound.period
#print axioms Xinghan.Plane.Frontier.edgeBest.all_periods
#print axioms Xinghan.Plane.Frontier.edgeBest.odd
#print axioms Xinghan.Plane.Frontier.forwardReads.mem
#print axioms Xinghan.Plane.Frontier.freeBound.count
#print axioms Xinghan.Plane.Frontier.edgeBest.count
#print axioms Xinghan.Plane.Frontier.outFrom.here
#print axioms Xinghan.Plane.Frontier.backInto.here
#print axioms Xinghan.Plane.Frontier.outFrom.keeps
#print axioms Xinghan.Plane.Frontier.backInto.keeps
#print axioms Xinghan.Plane.Frontier.freeBound.region
#print axioms Xinghan.Plane.Frontier.freeBound.ends
#print axioms Xinghan.Plane.Frontier.gate_cuts
#print axioms Xinghan.Plane.Frontier.freeBound.three
#print axioms Xinghan.Plane.Frontier.freeBound.direct
#print axioms Xinghan.Plane.Frontier.freeBound.sum_cuts
#print axioms Xinghan.Plane.Frontier.byLayer.step
#print axioms Xinghan.Plane.Frontier.byLayer.merge
#print axioms Xinghan.Plane.Frontier.byLayer.once
#print axioms Xinghan.Plane.Frontier.freeBound.unmet_sum
#print axioms Xinghan.Plane.Frontier.layerWalk.parity
#print axioms Xinghan.Plane.Frontier.freeBound.depth
#print axioms Xinghan.Plane.Frontier.freeBound.budget
#print axioms Xinghan.Plane.Frontier.edgeBest.budget
#print axioms Xinghan.Plane.Frontier.copyOn.valid
#print axioms Xinghan.Plane.Frontier.recolour_legal
#print axioms Xinghan.Plane.Frontier.rimReach.keeps
#print axioms Xinghan.Plane.Frontier.rimRoute.iff
#print axioms Xinghan.Plane.Frontier.FullFan.path_or_fill
#print axioms Xinghan.Plane.Frontier.FullFan.path_of_relabel
#print axioms Xinghan.Plane.Frontier.rimRoute.alone
#print axioms Xinghan.Plane.Frontier.rimRoute.same
#print axioms Xinghan.Plane.Frontier.rimLocked.alone
#print axioms Xinghan.Plane.Frontier.rimLocked.swap
#print axioms Xinghan.Plane.Frontier.rimLocked.all_read
#print axioms Xinghan.Plane.Frontier.FullFan.locked_or_fill
#print axioms Xinghan.Plane.Frontier.underThread.walk
#print axioms Xinghan.Plane.Frontier.underThread.complete
#print axioms Xinghan.Plane.Frontier.FullFan.threads_meet
#print axioms Xinghan.Plane.Frontier.onThread.swaps
#print axioms Xinghan.Plane.Frontier.fourHeld.disagree
#print axioms Xinghan.Plane.Frontier.FullFan.thread_conflict
#print axioms Xinghan.Plane.Frontier.heldTail.mirror
#print axioms Xinghan.Plane.Frontier.tailIndex
#print axioms Xinghan.Plane.Frontier.heldTail.full
#print axioms Xinghan.Plane.Frontier.heldTail.distinct
#print axioms Xinghan.Plane.Frontier.heldTail.separate
#print axioms Xinghan.Plane.Frontier.heldTail.doubled
#print axioms Xinghan.Plane.Frontier.heldTail.solo
#print axioms Xinghan.Plane.Frontier.heldTail.sides
#print axioms Xinghan.Plane.Frontier.heldTail.off_rim
#print axioms Xinghan.Plane.Frontier.FullFan.thread_away
#print axioms Xinghan.Plane.Frontier.FullFan.thread_moves
#print axioms Xinghan.Plane.Frontier.FullFan.tail_or_fill
#print axioms Xinghan.Plane.Frontier.FullFan.port_inj
#print axioms Xinghan.Plane.Frontier.FullFan.port_shift
#print axioms Xinghan.Plane.Frontier.FullFan.one_on_rim
#print axioms Xinghan.Plane.Frontier.FullFan.only_one
#print axioms Xinghan.Plane.Frontier.edgeLegal.change
#print axioms Xinghan.Plane.Frontier.FullFan.sight
#print axioms Xinghan.Plane.Frontier.FullFan.sight_critical
#print axioms Xinghan.Plane.Frontier.alwaysSees.unique
#print axioms Xinghan.Plane.Frontier.forcesHere.complete
#print axioms Xinghan.Plane.Frontier.alwaysSees.iff
#print axioms Xinghan.Plane.Frontier.keepsArcs.except_root
#print axioms Xinghan.Plane.Frontier.forcesHere.loop
#print axioms Xinghan.Plane.Frontier.forcesHere.iff
#print axioms Xinghan.Plane.Frontier.loopAtAll.iff
#print axioms Xinghan.Plane.Frontier.away_from_root
#print axioms Xinghan.Plane.Frontier.loopAtAll.section_path
#print axioms Xinghan.Plane.Frontier.loopAtAll.directions
#print axioms Xinghan.Plane.Frontier.two_name_map
#print axioms Xinghan.Plane.Frontier.loopAtAll.arbitrary
#print axioms Xinghan.Plane.Frontier.FullFan.every_loop
#print axioms Xinghan.Plane.Frontier.FullFan.deleted_route
#print axioms Xinghan.Plane.Frontier.twoRoom.enter
#print axioms Xinghan.Plane.Frontier.twoRoom.can_choose
#print axioms Xinghan.Plane.Frontier.twoRoom.iff
#print axioms Xinghan.Plane.Frontier.FullFan.two_free
#print axioms Xinghan.Plane.Frontier.sideRoom.in_disk
#print axioms Xinghan.Plane.Frontier.twoRoom.out_disk
#print axioms Xinghan.Plane.Frontier.FullFan.room_iff
#print axioms Xinghan.Plane.Frontier.FullFan.from_room
#print axioms Xinghan.Plane.Frontier.FullFan.no_room
#print axioms Xinghan.Plane.Frontier.signs_of_side_room
#print axioms Xinghan.Plane.Frontier.real_plane_of_side_room

#print Xinghan.Plane.SignGoal
#print Xinghan.Plane.BalanceGoal
#check Xinghan.Plane.first_placement
#check Xinghan.Plane.isolated_errors
#check Xinghan.Plane.real_plane_of_balance
#print Xinghan.Plane.ForestGoal
#check Xinghan.Plane.pinned_iff
#check Xinghan.Plane.real_plane_of_forest
#print Xinghan.Plane.EvenFiveGoal
#check Xinghan.Plane.real_plane_of_five
#print Xinghan.Plane.ClockGoal
#check Xinghan.Plane.same_five
#check Xinghan.Plane.real_plane_of_clock
#check Xinghan.Plane.minty_goal_iff
#check Xinghan.Plane.relabel_passage
#check Xinghan.Plane.start_five
#check Xinghan.Plane.twelve_sites
#print Xinghan.Plane.DoorGoal
#check Xinghan.Plane.real_plane_of_doors
#check Xinghan.Plane.rim_order
#check Xinghan.Plane.pair_exact
#check Xinghan.Plane.thread_iff
#check Xinghan.Plane.real_plane_of_threads
#check Xinghan.Plane.pentagon_crossing
#check Xinghan.Plane.drawing_planar
#check Xinghan.Plane.every_critical_clock
#print Xinghan.Reduction.MissingFive
#check Xinghan.Plane.real_plane_of_double_use
#check Xinghan.Plane.four_exits
#check Xinghan.Plane.quarter_iff
#check Xinghan.Plane.real_plane_of_projections
#check Xinghan.Plane.outer_weights
#check Xinghan.Plane.uniform_edge
#check Xinghan.Plane.coupled_five
#check Xinghan.Plane.four_across
#check Xinghan.Plane.no_almost_clique
#check Xinghan.Plane.edge_barrier
#check Xinghan.Plane.free_flanks
#check Xinghan.Plane.frozen_triple
#check Xinghan.Plane.spanning_count
#check Xinghan.Plane.must_vanish
#print Xinghan.Plane.SpanningGoal
#check Xinghan.Plane.real_plane_of_spanning
#check Xinghan.Plane.signed_routes
#check Xinghan.Plane.link_from_sum
#check Xinghan.Plane.repair_fault
#check Xinghan.Plane.repair_from_span
#check Xinghan.Plane.colour_from_span
#check Xinghan.Plane.expand_shelter
#check Xinghan.Plane.discard_tests
#check Xinghan.Plane.repair_with_tests
#print Xinghan.Plane.TestedGoal
#check Xinghan.Plane.real_plane_of_tests
#check Xinghan.Plane.square_balance
#check Xinghan.Plane.fixed_ninth
#check Xinghan.Plane.end_connection
#check Xinghan.Plane.one_ninth
#check Xinghan.Plane.ten_cells
#check Xinghan.Plane.fraction_wheel
#check Xinghan.Plane.trace_spread
#check Xinghan.Plane.level_double
#check Xinghan.Plane.short_connection
#check Xinghan.Plane.wheel_exception
#print Xinghan.Plane.FractionGoal
#check Xinghan.Plane.real_plane_of_fractions
#check Xinghan.Plane.transfer_flags
#check Xinghan.Plane.self_resonates
#check Xinghan.Plane.recover_disk
#check Xinghan.Plane.score_rigid
#check Xinghan.Plane.cut_inherited
#check Xinghan.Plane.band_connection
#check Xinghan.Plane.moment_forces
#check Xinghan.Plane.disk_formula
#check Xinghan.Plane.moment_expansion
#check Xinghan.Plane.highest_moment
#check Xinghan.Plane.visible_disk
#check Xinghan.Plane.disk_chain
#check Xinghan.Plane.disk_lower_bound
#print Xinghan.Plane.RimArc
#check Xinghan.Plane.rim_connection
#check Xinghan.Plane.free_incoming
#check Xinghan.Plane.local_total
#check Xinghan.Plane.peel_all
#check Xinghan.Plane.turn_sum
#check Xinghan.Plane.mark_basis
#check Xinghan.Plane.count_by_marks
#print Xinghan.Plane.arcKernel
#check Xinghan.Plane.kernel_linked
#check Xinghan.Plane.both_linked
#check Xinghan.Plane.kernel_bound
#check Xinghan.Plane.mass_formula
#check Xinghan.Plane.kernel_factorial
#check Xinghan.Plane.factorial_fraction
#check Xinghan.Plane.third_signal_routes
#check Xinghan.Plane.third_path
#check Xinghan.Plane.product_of_lists
#check Xinghan.Plane.third_identity
#check Xinghan.Plane.repair_from_coefficient
#check Xinghan.Plane.all_masks_iff
#check Xinghan.Plane.mask_lift
#print Xinghan.Plane.MaskGoal
#print Xinghan.Plane.AllPartsGoal
#check Xinghan.Plane.full_of_tests
#check Xinghan.Plane.real_plane_of_masks
#check Xinghan.Plane.no_third_contact
#check Xinghan.Plane.contact_bound
#check Xinghan.Plane.half_neighbours
#check Xinghan.Plane.twelve_quiet
#check Xinghan.Plane.three_medium
#check Xinghan.Plane.light_centres
#check Xinghan.Plane.visible_single
#check Xinghan.Plane.test_count
#check Xinghan.Plane.test_triangle
#check Xinghan.Plane.diagonal_positive
#check Xinghan.Plane.two_joins_colour
#check Xinghan.Plane.restore_sides
#check Xinghan.Plane.forced_pair
#check Xinghan.Plane.twelve_twins
#check Xinghan.Plane.three_positive
#check Xinghan.Plane.fill_three
#check Xinghan.Plane.count_joins
#check Xinghan.Plane.many_tests
#print Xinghan.Plane.SideTestGoal
#check Xinghan.Plane.real_plane_of_side_tests
#check Xinghan.Plane.centre_options
#check Xinghan.Plane.fits_mismatch
#check Xinghan.Plane.replace_both
#check Xinghan.Plane.extend_mismatch
#check Xinghan.Plane.fits_iff_three
#print Xinghan.Plane.Spin.Flexible
#print Xinghan.Plane.Spin.swapStep
#check Xinghan.Plane.Spin.pass
#check Xinghan.Plane.Spin.telescope
#check Xinghan.Plane.Spin.slide_sum
#check Xinghan.Plane.Spin.at_zero
#check Xinghan.Plane.Spin.sum_weight
#check Xinghan.Plane.Spin.lost_before
#check Xinghan.Plane.Spin.only_linked
#check Xinghan.Plane.Spin.any_union
#check Xinghan.Plane.Spin.from_given
#check Xinghan.Plane.Spin.light_pair
#check Xinghan.Plane.Spin.two_costs
#check Xinghan.Plane.Spin.sealed_ratio
#check Xinghan.Plane.Spin.exit_of_imbalance
#check Xinghan.Plane.Spin.pair_identity
#check Xinghan.Plane.Spin.extra_eq
#check Xinghan.Plane.Spin.diag_signed
#check Xinghan.Plane.Spin.wheel_ratio
#check Xinghan.Plane.Spin.quarter_by_paths
#check Xinghan.Plane.Spin.one_cut
#check Xinghan.Plane.Spin.gap_iff
#print Xinghan.Plane.Spin.GapGoal
#check Xinghan.Plane.Spin.gap_goal_iff
#check Xinghan.Plane.Spin.real_plane_of_gap
#check Xinghan.Plane.Canopy.undo_gap
#check Xinghan.Plane.Canopy.gap_undo
#check Xinghan.Plane.Canopy.transport_iff
#check Xinghan.Plane.Canopy.transport_comp
#check Xinghan.Plane.Canopy.shared_iff
#check Xinghan.Plane.Canopy.run_iff
#check Xinghan.Plane.Canopy.product_labels
#check Xinghan.Plane.Canopy.rigid
#check Xinghan.Plane.Canopy.captured
#check Xinghan.Plane.Canopy.crossed_impossible
#check Xinghan.Plane.Canopy.ordered_works
#check Xinghan.Plane.Canopy.shared_strip
#check Xinghan.Plane.Canopy.each_fan
#check Xinghan.Plane.Canopy.schedule
#check Xinghan.Plane.Canopy.two_fans
#check Xinghan.Plane.Canopy.nonzero_fans
#check Xinghan.Plane.Canopy.secure_fans
#check Xinghan.Plane.Canopy.grow_left
#check Xinghan.Plane.Canopy.grow_right
#check Xinghan.Plane.Canopy.secure_turn
#check Xinghan.Plane.Canopy.rules_sound
#check Xinghan.Plane.Canopy.rules_nonzero
#print Xinghan.Plane.Canopy.TreeGoal
#check Xinghan.Plane.Canopy.tree_iff_ternary
#print Xinghan.Plane.Canopy.TwoBitsGoal
#check Xinghan.Plane.Canopy.bits_suffice
#check Xinghan.Plane.Canopy.check_layout
#check Xinghan.Plane.Canopy.flux_layout
#check Xinghan.Plane.Canopy.no_cross
#check Xinghan.Plane.Canopy.one_corner
#check Xinghan.Plane.Canopy.fixed_switch
#check Xinghan.Plane.Canopy.stripe
#check Xinghan.Plane.Canopy.weighted_law
#check Xinghan.Plane.Canopy.totals_law
#check Xinghan.Plane.Canopy.tabulate
#check Xinghan.Plane.Canopy.around_strip
#check Xinghan.Plane.Canopy.make_bits
#check Xinghan.Plane.Canopy.two_more
#check Xinghan.Plane.Canopy.tree_iff_bits
#check Xinghan.Plane.Canopy.pair_iff
#check Xinghan.Plane.Canopy.fee_balance
#check Xinghan.Plane.Canopy.no_opposite
#check Xinghan.Plane.Canopy.one_strand
#check Xinghan.Plane.Canopy.strand_square
#check Xinghan.Plane.Canopy.supported_by_neighbor
#check Xinghan.Plane.Canopy.closed_power
#check Xinghan.Plane.Canopy.cell_power
#check Xinghan.Plane.Canopy.extract_run
#check Xinghan.Plane.Canopy.window
#check Xinghan.Plane.Canopy.excludes
#check Xinghan.Plane.Canopy.pool_bound
#check Xinghan.Plane.Canopy.block_bound
#print Xinghan.Plane.Canopy.DensityGoal
#check Xinghan.Plane.Canopy.density_suffices
#check Xinghan.Plane.Canopy.growth_step
#check Xinghan.Plane.Canopy.full_growth
#check Xinghan.Plane.Canopy.compare_bound
#check Xinghan.Plane.Canopy.density_iff
#check Xinghan.Plane.Canopy.menu_iff
#check Xinghan.Plane.Canopy.menu_size
#check Xinghan.Plane.Canopy.second_census
#check Xinghan.Plane.Canopy.second_lower
#check Xinghan.Plane.Canopy.fraction_floor
#check Xinghan.Plane.Canopy.unconditional
#check Xinghan.Plane.Canopy.unplug
#check Xinghan.Plane.Canopy.overlap_ways
#check Xinghan.Plane.Canopy.factor_ways
#check Xinghan.Plane.Canopy.factor_iff
#check Xinghan.Plane.Canopy.isolate
#check Xinghan.Plane.Canopy.twice_local
#check Xinghan.Plane.Canopy.tuned_iff
#check Xinghan.Plane.Canopy.tuned_sum
#check Xinghan.Plane.Canopy.tuned_cost
#check Xinghan.Plane.Canopy.unavoidable_loss
#print Xinghan.Plane.Canopy.RawGoal
#check Xinghan.Plane.Canopy.sufficient_ratio
#check Xinghan.Plane.Canopy.six_barrier
#check Xinghan.Plane.Canopy.raw_impossible
#check Xinghan.Plane.Canopy.four_swap
#check Xinghan.Plane.Canopy.unequal_local
#check Xinghan.Plane.Canopy.locally_equal
#check Xinghan.Plane.Canopy.meter_mean
#check Xinghan.Plane.Canopy.bias
#check Xinghan.Plane.Canopy.same_observation
#check Xinghan.Plane.Canopy.blind_barrier
#print Xinghan.Plane.Canopy.UsesWindows
#check Xinghan.Plane.Canopy.memory_limit
#check Xinghan.Plane.Canopy.no_fixed_window
#check Xinghan.Plane.Canopy.graft_iff
#print Xinghan.Plane.Canopy.Seam
#check Xinghan.Plane.Canopy.seam_iff
#check Xinghan.Plane.Canopy.smaller_caps
#check Xinghan.Plane.Canopy.two_seam
#check Xinghan.Plane.Canopy.vary_self
#check Xinghan.Plane.Canopy.fork_rule
#check Xinghan.Plane.Canopy.vary_read
#check Xinghan.Plane.Canopy.inside_change
#check Xinghan.Plane.Canopy.outside_change
#check Xinghan.Plane.Canopy.inner_law
#check Xinghan.Plane.Canopy.outer_law
#check Xinghan.Plane.Canopy.four_relation
#check Xinghan.Plane.Canopy.two_forms
#check Xinghan.Plane.Canopy.three_seam
#check Xinghan.Plane.Canopy.remove_short
#check Xinghan.Plane.Canopy.wheel_meet
#check Xinghan.Plane.Canopy.five_current
#check Xinghan.Plane.Canopy.rebase_run
#check Xinghan.Plane.Canopy.caps_from_trees
#check Xinghan.Plane.Canopy.wheel_adjacent
#check Xinghan.Plane.Canopy.four_seam
#check Xinghan.Plane.Canopy.remove_four
#check Xinghan.Plane.Canopy.only_obstruction
#check Xinghan.Plane.Canopy.star_seam
#print Xinghan.Plane.Canopy.RigidSide
#print Xinghan.Plane.Canopy.EveryOrigin
#print Xinghan.Plane.Canopy.RigidGoal
#check Xinghan.Plane.Canopy.rigid_iff
#print Xinghan.Plane.Pairing.Perfect
#print Xinghan.Plane.Pairing.Parity
#print Xinghan.Plane.Pairing.Cover
#check Xinghan.Plane.Pairing.Cover.tait
#check Xinghan.Plane.Pairing.write_cover
#check Xinghan.Plane.Pairing.exactRecord
#check Xinghan.Plane.Pairing.count_exact
#check Xinghan.Plane.Pairing.concentrate
#check Xinghan.Plane.Pairing.sent_iff
#print Xinghan.Plane.Pairing.EvenBlocks
#check Xinghan.Plane.Pairing.match_iff
#check Xinghan.Plane.Pairing.mate_iff
#print Xinghan.Plane.Pairing.MatchingGoal
#check Xinghan.Plane.Pairing.matching_iff
#check Xinghan.Plane.Pairing.real_plane_of_matching
#check Xinghan.Plane.Pairing.three_out
#check Xinghan.Plane.Pairing.counting
#check Xinghan.Plane.Pairing.get_simple
#check Xinghan.Plane.Pairing.avoid_two
#check Xinghan.Plane.Pairing.through_edge
#check Xinghan.Plane.Pairing.first_match
#print Xinghan.Plane.Pairing.OddTest
#check Xinghan.Plane.Pairing.two_tests
#check Xinghan.Plane.Pairing.blocks_all
#check Xinghan.Plane.Pairing.OddTest.odd_foot
#check Xinghan.Plane.Pairing.OddTest.saturated
#check Xinghan.Plane.Pairing.one_missed
#check Xinghan.Plane.Pairing.avoid_saturation
#check Xinghan.Plane.Marginal.supported
#check Xinghan.Plane.Marginal.find_step
#check Xinghan.Plane.Marginal.from_tight
#check Xinghan.Plane.Marginal.contract
#check Xinghan.Plane.Marginal.combine
#check Xinghan.Plane.Marginal.decompose
#check Xinghan.Plane.Marginal.mixed_iff
#check Xinghan.Plane.Marginal.thirds_on_plane
#check Xinghan.Plane.Marginal.chosen_perfect
#check Xinghan.Plane.Marginal.many_tests
#check Xinghan.Plane.Marginal.three_tests
#check Xinghan.Plane.Marginal.five_fives
#check Xinghan.Plane.Marginal.sixth
#check Xinghan.Plane.Marginal.equality_rule
#check Xinghan.Plane.Marginal.extreme
#check Xinghan.Plane.Marginal.signed_middle
#check Xinghan.Plane.Marginal.critical_family
#check Xinghan.Plane.Marginal.signed_family
#check Xinghan.Plane.Marginal.six_fives
#check Xinghan.Plane.Marginal.common_pair
#check Xinghan.Plane.Marginal.preserve
#check Xinghan.Plane.Marginal.find_pair
#check Xinghan.Plane.Marginal.common_middle
#check Xinghan.Plane.Marginal.integrate_bits
#check Xinghan.Plane.Marginal.crossing
#check Xinghan.Plane.Marginal.trace_triangle
#check Xinghan.Plane.Marginal.separated
#check Xinghan.Plane.Marginal.no_polar_five
#check Xinghan.Plane.Marginal.middle_five
#check Xinghan.Plane.Marginal.critical_five
#check Xinghan.Plane.Marginal.six_together
#check Xinghan.Plane.Marginal.share_iff
#check Xinghan.Plane.Marginal.ceiling
#check Xinghan.Plane.Marginal.full_share
#check Xinghan.Plane.Marginal.partner_iff
#check Xinghan.Plane.Marginal.share_colours
#check Xinghan.Plane.Marginal.graph_iff_share
#check Xinghan.Plane.Marginal.finite_ceiling
#check Xinghan.Plane.Marginal.third_iff
#check Xinghan.Plane.Marginal.real_plane_of_third
#check Xinghan.Plane.Marginal.threshold
#check Xinghan.Plane.Marginal.attain_price
#check Xinghan.Plane.Marginal.bottleneck_or_third
#check Xinghan.Plane.Marginal.tilt_cut
#check Xinghan.Plane.Marginal.rigid_iff
#check Xinghan.Plane.Marginal.advance_iff
#check Xinghan.Plane.Marginal.rechoose
#check Xinghan.Plane.Marginal.thin_contact
#check Xinghan.Plane.Marginal.pivot
#check Xinghan.Plane.Marginal.skip
#check Xinghan.Plane.Marginal.skip_below
#check Xinghan.Plane.Marginal.best_exists
#check Xinghan.Plane.Marginal.best_exit
#check Xinghan.Plane.Marginal.raise_share
#check Xinghan.Plane.Marginal.small_implies_four
#check Xinghan.Plane.Frontier.reads.sound
#check Xinghan.Plane.Frontier.rich_all
#check Xinghan.Plane.Frontier.fan_reads
#check Xinghan.Plane.Frontier.hub_iff
#check Xinghan.Plane.Frontier.lost_colour
#check Xinghan.Plane.Frontier.Five.change
#check Xinghan.Plane.Frontier.safe_pass
#check Xinghan.Plane.Frontier.five_pass
#check Xinghan.Plane.Frontier.five_exact
#check Xinghan.Plane.Frontier.covers_iff_five
#check Xinghan.Plane.Frontier.actual_hub
#check Xinghan.Plane.Frontier.due_to_return
#check Xinghan.Plane.Frontier.hypothetical
#check Xinghan.Plane.Frontier.one_step
#check Xinghan.Plane.Frontier.one_step_iff
#check Xinghan.Plane.Frontier.real_plane_of_step
#check Xinghan.Plane.Frontier.swap_one
#check Xinghan.Plane.Frontier.moment_zero
#check Xinghan.Plane.Frontier.pinned_zero
#check Xinghan.Plane.Frontier.grid_zero
#check Xinghan.Plane.Frontier.Patch.partner
#check Xinghan.Plane.Frontier.Patch.eliminate
#check Xinghan.Plane.Frontier.Patch.rigid
#check Xinghan.Plane.Frontier.Patch.intersection
#check Xinghan.Plane.Frontier.Patch.characterize
#check Xinghan.Plane.Frontier.sector_profile
#check Xinghan.Plane.Frontier.sector_exit
#check Xinghan.Plane.Frontier.two_iff
#check Xinghan.Plane.Frontier.double_profile
#check Xinghan.Plane.Frontier.double_shared
#check Xinghan.Plane.Frontier.Patch.signed_window
#check Xinghan.Plane.Frontier.factor_window
#check Xinghan.Plane.Frontier.site_identity
#check Xinghan.Plane.Frontier.two_thin
#check Xinghan.Plane.Frontier.Patch.sector_sum
#check Xinghan.Plane.Frontier.Patch.required_debt
#check Xinghan.Plane.Frontier.diamond_return
#check Xinghan.Plane.Frontier.ink_mono
#check Xinghan.Plane.Frontier.exterior_return
#check Xinghan.Plane.Frontier.Patch.rigid_corner
#check Xinghan.Plane.Frontier.Lines.inside
#check Xinghan.Plane.Frontier.line_space
#check Xinghan.Plane.Frontier.Stalled.lines
#check Xinghan.Plane.Frontier.Lines.protected
#check Xinghan.Plane.Frontier.pivot_run
#check Xinghan.Plane.Frontier.pass0202021213
#check Xinghan.Plane.Frontier.pass0202121232
#check Xinghan.Plane.Frontier.pass0202023232
#check Xinghan.Plane.Frontier.Stalled.same_odds
#check Xinghan.Plane.Frontier.striped_exit
#check Xinghan.Plane.Frontier.anchored_exit
#check Xinghan.Plane.Frontier.anchor_return
#check Xinghan.Plane.Frontier.anchored_rim
#check Xinghan.Plane.Frontier.all_roots
#check Xinghan.Plane.Frontier.draw_fibres
#check Xinghan.Plane.Frontier.no_chords
#check Xinghan.Plane.Frontier.interlace_order
#check Xinghan.Plane.Frontier.apex_order
#check Xinghan.Plane.Frontier.apex_disk
#check Xinghan.Plane.Frontier.apex_split
#check Xinghan.Plane.Frontier.apex_arc
#check Xinghan.Plane.Frontier.Surrounds.arc
#check Xinghan.Plane.Frontier.Surrounds.hexagon
#check Xinghan.Plane.Frontier.outside_same
#check Xinghan.Plane.Frontier.fill_surround
#check Xinghan.Plane.Frontier.restore_all
#check Xinghan.Plane.Frontier.no_free_petals
#check Xinghan.Plane.Frontier.shared_pair
#check Xinghan.Plane.Frontier.square_ways
#check Xinghan.Plane.Frontier.Cap.ways
#check Xinghan.Plane.Frontier.SquareBand.tight
#check Xinghan.Plane.Frontier.agreeOn.align
#check Xinghan.Plane.Frontier.glue_fence
#check Xinghan.Plane.Frontier.no_square_fence
#check Xinghan.Plane.Frontier.pocket_short
#check Xinghan.Plane.Frontier.Petals.short_chord
#check Xinghan.Plane.Frontier.Petals.joints
#check Xinghan.Plane.Frontier.no_petals
#check Xinghan.Plane.Frontier.corner_region
#check Xinghan.Plane.Frontier.corner_planar
#check Xinghan.Plane.Frontier.add_corner
#check Xinghan.Plane.Frontier.maximal_net
#check Xinghan.Plane.Frontier.MaximalNet.consecutive
#check Xinghan.Plane.Frontier.MaximalNet.common
#check Xinghan.Plane.Frontier.ApexRim.shortcut
#check Xinghan.Plane.Frontier.first_lap
#check Xinghan.Plane.Frontier.drawing_fan
#check Xinghan.Plane.Frontier.MaximalNet.fan
#check Xinghan.Plane.Frontier.MaximalNet.no_empty_square
#check Xinghan.Plane.Frontier.MaximalNet.square_diagonal
#check Xinghan.Plane.Frontier.FullFan.all_joints
#check Xinghan.Plane.Frontier.joint_unique
#check Xinghan.Plane.Frontier.ExtraAt.sides
#check Xinghan.Plane.Frontier.build_ten
#check Xinghan.Plane.Frontier.MaximalNet.five_exception
#check Xinghan.Plane.Frontier.weighted_bound
#check Xinghan.Plane.Frontier.MaximalNet.candidate
#check Xinghan.Plane.Frontier.MaximalNet.twelve
#check Xinghan.Plane.Frontier.candidate_credit
#check Xinghan.Plane.Frontier.MaximalNet.eighteen
#print Xinghan.Plane.Frontier.RemainingRings
#check Xinghan.Plane.Frontier.signs_of_remaining
#check Xinghan.Plane.Frontier.plane_of_remaining
#check Xinghan.Plane.Frontier.ApexRim.through_zero
#check Xinghan.Plane.Frontier.FullFan.hit
#check Xinghan.Plane.Frontier.MaximalNet.separator_degree
#check Xinghan.Plane.Frontier.MaximalNet.five_connected
#check Xinghan.Plane.Frontier.FiveBand.cap
#check Xinghan.Plane.Frontier.FiveCap.pivot
#check Xinghan.Plane.Frontier.FiveCap.spare
#check Xinghan.Plane.Frontier.spots_complete
#check Xinghan.Plane.Frontier.matching_trace
#check Xinghan.Plane.Frontier.spare_twin
#check Xinghan.Plane.Frontier.pivot_rows
#check Xinghan.Plane.Frontier.pent_grid
#check Xinghan.Plane.Frontier.trace_to_count
#check Xinghan.Plane.Frontier.FiveCap.current
#check Xinghan.Plane.Frontier.meet_pentagon
#check Xinghan.Plane.Frontier.MaximalNet.pentagon
#check Xinghan.Plane.Frontier.extra_gather
#check Xinghan.Plane.Frontier.both_centres
#check Xinghan.Plane.Frontier.separator_no_three
#check Xinghan.Plane.Frontier.SmallCut.no_triangle
#check Xinghan.Plane.Frontier.SmallCut.cycle
#check Xinghan.Plane.Frontier.MaximalNet.fence_five
#check Xinghan.Plane.Frontier.MaximalNet.internal_six
#check Xinghan.Plane.Frontier.MaximalNet.small_cut_is_neighbourhood
#check Xinghan.Plane.Frontier.cut_pull
#check Xinghan.Plane.Frontier.MaximalNet.safe_contraction
#check Xinghan.Plane.Frontier.contraction_paint
#check Xinghan.Plane.Frontier.fork_restore
#check Xinghan.Plane.Frontier.FullFan.raised
#check Xinghan.Plane.Frontier.FullFan.clear
#check Xinghan.Plane.Frontier.ArcExtension
#check Xinghan.Plane.Frontier.MaximalNet.forbid_arc
#check Xinghan.Plane.Frontier.MaximalNet.isolated_forbids_eight
#check Xinghan.Plane.Frontier.MaximalNet.triple_forbids_seven
#check Xinghan.Plane.Frontier.change_mark
#check Xinghan.Plane.Frontier.FullFan.mark_step
#check Xinghan.Plane.Frontier.FullFan.one_number
#check Xinghan.Plane.Frontier.FullFan.first_positive
#check Xinghan.Plane.Frontier.FullFan.merge_iff
#check Xinghan.Plane.Frontier.FullFan.fifteen
#check Xinghan.Plane.Frontier.ArcBarrier
#check Xinghan.Plane.Frontier.ArcFree
#check Xinghan.Plane.Frontier.FullFan.barrier
#check Xinghan.Plane.Frontier.MaximalNet.isolated_barriers
#check Xinghan.Plane.Frontier.FiveCap.transfer
#check Xinghan.Plane.Frontier.FiveCap.residual_constant
#check Xinghan.Plane.Frontier.FullFan.exit_iff
#check Xinghan.Plane.Frontier.FiveCap.excursion
#check Xinghan.Plane.Frontier.FiveCap.flat_iff
#check Xinghan.Plane.Frontier.FullFan.recovery
#check Xinghan.Plane.Frontier.FullFan.strict_gain
#check Xinghan.Plane.Frontier.FullFan.at_spoke
#check Xinghan.Plane.Frontier.FullFan.arc_iff
#check Xinghan.Plane.Frontier.FullFan.opens
#check Xinghan.Plane.Frontier.FullFan.failure_iff
#check Xinghan.Plane.Frontier.two_pivots
#check Xinghan.Plane.Frontier.FullFan.two_agree
#check Xinghan.Plane.Frontier.FullFan.two_arc_test
#check Xinghan.Plane.Frontier.Saturated.opposite_lace
#check Xinghan.Plane.Frontier.Saturated.triangle_sum
#check Xinghan.Plane.Frontier.Saturated.crossing_split
#check Xinghan.Plane.Frontier.FullFan.six_holes
#check Xinghan.Plane.Frontier.FullFan.six_sector
#check Xinghan.Plane.Frontier.Saturated.triple_positive
#check Xinghan.Plane.Frontier.FullFan.sector_routes
#check Xinghan.Plane.Frontier.MaximalNet.exchange
#check Xinghan.Plane.Frontier.MaximalNet.two_pairs
#check Xinghan.Plane.Frontier.FullFan.force_triple
#check Xinghan.Plane.Frontier.FullFan.two_of_three
#check Xinghan.Plane.Frontier.prefix_conservation
#check Xinghan.Plane.Frontier.TriangleDisk.pair_zero
#check Xinghan.Plane.Frontier.TriangleDisk.excluded
#check Xinghan.Plane.Frontier.TriangleDisk.no_lace
#check Xinghan.Plane.Frontier.outer_five
#check Xinghan.Plane.Frontier.outer_bridge
#check Xinghan.Plane.Frontier.PairOnSix.around
#check Xinghan.Plane.Frontier.FullFan.pair_blocks
#check Xinghan.Plane.Frontier.FullFan.four_starts
#check Xinghan.Plane.Frontier.FullFan.no_three_at
#check Xinghan.Plane.Frontier.Saturated.unlabelled
#check Xinghan.Plane.Frontier.FullFan.radial_count
#check Xinghan.Plane.Frontier.FullFan.radial_five
#check Xinghan.Plane.Frontier.Saturated.six_balance
#check Xinghan.Plane.Frontier.SixBalance.total_weight
#check Xinghan.Plane.Frontier.FullFan.pinned_pair
#check Xinghan.Plane.Frontier.FullFan.two_heavier
#check Xinghan.Plane.Frontier.bucket_singles
#check Xinghan.Plane.Frontier.six_alone_total
#check Xinghan.Plane.Frontier.Saturated.solo_total
#check Xinghan.Plane.Frontier.FullFan.solo_count
#check Xinghan.Plane.Frontier.FullFan.ten_mass
#check Xinghan.Plane.Frontier.FullFan.more_than_five
#check Xinghan.Plane.Frontier.FullFan.twice_five
#check Xinghan.Plane.Frontier.FullFan.second_pair
#check Xinghan.Plane.Frontier.caught_inside
#check Xinghan.Plane.Frontier.whole_window
#check Xinghan.Plane.Frontier.window_floor
#check Xinghan.Plane.Frontier.window_hall
#check Xinghan.Plane.Frontier.window_bound
#check Xinghan.Plane.Frontier.window_access
#check Xinghan.Plane.Frontier.nine_forbidden
#check Xinghan.Plane.Frontier.batch_price
#check Xinghan.Plane.Frontier.orbit_floor
#check Xinghan.Plane.Frontier.mixed_iff
#check Xinghan.Plane.Frontier.packed_orbit
#check Xinghan.Plane.Frontier.missing_after_swap
#check Xinghan.Plane.Frontier.joint_floor
#check Xinghan.Plane.Frontier.solo_certificate
#check Xinghan.Plane.Frontier.no_records
#check Xinghan.Plane.Frontier.FiveCap.five_gaps
#check Xinghan.Plane.Frontier.PentBudget.pack
#check Xinghan.Plane.Frontier.PentDeck.minimal
#check Xinghan.Plane.Frontier.FiveCap.no_empty_iff
#check Xinghan.Plane.Frontier.FullFan.deck_exit
#check Xinghan.Plane.Frontier.coupled_gaps
#check Xinghan.Plane.Frontier.FiveCap.alternative
#check Xinghan.Plane.Frontier.FiveCap.two_levels
#check Xinghan.Plane.Frontier.ear_trade
#check Xinghan.Plane.Frontier.ear_double
#check Xinghan.Plane.Frontier.SealedDisk.move
#check Xinghan.Plane.Frontier.SealedDisk.left_route
#check Xinghan.Plane.Frontier.SealedDisk.edge_return
#check Xinghan.Plane.Frontier.SealedDisk.edge_half
#check Xinghan.Plane.Frontier.FiveCap.eight
#check Xinghan.Plane.Frontier.FullFan.eight_multiple
#check Xinghan.Plane.Frontier.SealedDisk.five_exchange
#check Xinghan.Plane.Frontier.FiveCap.exchange_row
#check Xinghan.Plane.Frontier.FiveCap.sheet_symmetry
#check Xinghan.Plane.Frontier.FullFan.exit_by_sheet
#check Xinghan.Plane.Frontier.FiveViews.same
#check Xinghan.Plane.Frontier.FiveViews.witness
#check Xinghan.Plane.Frontier.allViews.short_pair
#check Xinghan.Plane.Frontier.allViews.long_pair
#check Xinghan.Plane.Frontier.FiveViews.metric
#check Xinghan.Plane.Frontier.FiveViews.hypermetric
#check Xinghan.Plane.Frontier.FullFan.exit_by_form
#check Xinghan.Plane.Frontier.FiveViews.three
#check Xinghan.Plane.Frontier.FiveViews.long_max
#check Xinghan.Plane.Frontier.FiveViews.sum_bound
#check Xinghan.Plane.Frontier.FiveViews.tag_weight
#check Xinghan.Plane.Frontier.FullFan.nested_measure
#check Xinghan.Plane.Frontier.ExtraAt.split_mass
#check Xinghan.Plane.Frontier.FullFan.gap_loop
#check Xinghan.Plane.Frontier.FullFan.six_floor
#check Xinghan.Plane.Frontier.FullFan.two_sixes
#check Xinghan.Plane.Frontier.FullFan.four_sixes
#check Xinghan.Plane.Frontier.FiveViews.twin_balance
#check Xinghan.Plane.Frontier.FullFan.twin_size
#check Xinghan.Plane.Frontier.FullFan.twin_one
#check Xinghan.Plane.Frontier.FullFan.recognise
#check Xinghan.Plane.Frontier.FullFan.twin_link
#check Xinghan.Plane.Frontier.FullFan.touch_boundary
#check Xinghan.Plane.Frontier.FullFan.edge_cap
#check Xinghan.Plane.Frontier.pair_bound_by
#check Xinghan.Plane.Frontier.pair_mix
#check Xinghan.Plane.Frontier.FullFan.six_obstruction
#check Xinghan.Plane.Frontier.FullFan.float_choice
#check Xinghan.Plane.Frontier.FullFan.forbid_readers
#check Xinghan.Plane.Frontier.FullFan.separated_sixes
#check Xinghan.Plane.Frontier.no_three_planar
#check Xinghan.Plane.Frontier.FullFan.cross_bound
#check Xinghan.Plane.Frontier.FullFan.cross_choice
#check Xinghan.Plane.Frontier.FullFan.any_two_sixes
#check Xinghan.Plane.Frontier.FullFan.avoid_first
#check Xinghan.Plane.Frontier.FullFan.nearby_except
#check Xinghan.Plane.Frontier.FullFan.directions
#check Xinghan.Plane.Frontier.twoDirections.large
#check Xinghan.Plane.Frontier.FullFan.forty
#check Xinghan.Plane.Frontier.MaximalNet.node_three
#check Xinghan.Plane.Frontier.MaximalNet.cancel_outside
#check Xinghan.Plane.Frontier.FullFan.odd_line
#check Xinghan.Plane.Frontier.FullFan.ban_stamps
#check Xinghan.Plane.Frontier.FullFan.no_ten_loop
#check Xinghan.Plane.Frontier.FullFan.no_return_two
#check Xinghan.Plane.Frontier.FullFan.two_witnesses
#check Xinghan.Plane.Frontier.FullFan.at_least_twice
#check Xinghan.Plane.Frontier.FullFan.no_ten_offset
#check Xinghan.Plane.Frontier.FullFan.twenty
#check Xinghan.Plane.Frontier.FullFan.force_move
#check Xinghan.Plane.Frontier.FullFan.rests_alternate
#check Xinghan.Plane.Frontier.FullFan.same_sides
#check Xinghan.Plane.Frontier.ExtraAt.ten_fixed
#check Xinghan.Plane.Frontier.FullFan.low_fixed
#check Xinghan.Plane.Frontier.FullFan.difference_site
#check Xinghan.Plane.Frontier.FullFan.deep_only
#check Xinghan.Plane.Frontier.FullFan.cell_balance
#check Xinghan.Plane.Frontier.FullFan.sign_cut
#check Xinghan.Plane.Frontier.FullFan.under_sixty
#check Xinghan.Plane.Frontier.FullFan.short_change
#check Xinghan.Plane.Frontier.FullFan.joint_anchor
#check Xinghan.Plane.Frontier.FullFan.outer_equal
#check Xinghan.Plane.Frontier.FullFan.outer_sixty
#check Xinghan.Plane.Frontier.FullFan.three_track
#check Xinghan.Plane.Frontier.ThreeTrack.tracks
#check Xinghan.Plane.Frontier.ThreeTrack.identify
#check Xinghan.Plane.Frontier.ThreeTrack.cross
#check Xinghan.Plane.Frontier.ThreeTrack.triangle
#check Xinghan.Plane.Frontier.ThreeTrack.repeat_next
#check Xinghan.Plane.Frontier.ThreeTrack.dichotomy
#check Xinghan.Plane.Frontier.ThreeTrack.two_fixed
#check Xinghan.Plane.Frontier.inkSum_ne
#check Xinghan.Plane.Frontier.clock_closed_sum
#check Xinghan.Plane.Frontier.FullFan.no_three_rows
#check Xinghan.Plane.Frontier.FullFan.forty_or_sixty
#check Xinghan.Plane.Frontier.EarTest.wide
#check Xinghan.Plane.Frontier.all_lengths_fail
#check Xinghan.Plane.Frontier.FullFan.one_fan_test
#check Xinghan.Plane.Frontier.FullFan.full_words
#check Xinghan.Plane.Frontier.FullFan.tests_before
#check Xinghan.Plane.Frontier.FullFan.tests_after
#check Xinghan.Plane.Frontier.exact_table_iff
#check Xinghan.Plane.Frontier.combines.project
#check Xinghan.Plane.Frontier.power_word_iff
#check Xinghan.Plane.Frontier.ringTags.exact
#check Xinghan.Plane.Frontier.power_pins_unique
#check Xinghan.Plane.Frontier.no_power_plane
#check Xinghan.Plane.Frontier.FullFan.simulation
#check Xinghan.Plane.Frontier.FullFan.five_alternate
#check Xinghan.Plane.Frontier.FullFan.no_five_bits
#check Xinghan.Plane.Frontier.FullFan.edge_three_times
#check Xinghan.Plane.Frontier.DiskSum.five_alternate
#check Xinghan.Plane.Frontier.decode.law
#check Xinghan.Plane.Frontier.DiskSum.has_snag
#check Xinghan.Plane.Frontier.FullFan.has_snag
#check Xinghan.Plane.Frontier.weakTen.spread
#check Xinghan.Plane.Frontier.DiskSum.local_choice
#check Xinghan.Plane.Frontier.FullFan.twin_sides
#check Xinghan.Plane.Frontier.FullFan.twin_read
#check Xinghan.Plane.Frontier.FullFan.four_or_near
#check Xinghan.Plane.Frontier.FullFan.snag_size
#check Xinghan.Plane.Frontier.FullFan.weak_sixty
#check Xinghan.Plane.Frontier.faceMarks.turn
#check Xinghan.Plane.Frontier.faceMarks.root_turn
#check Xinghan.Plane.Frontier.DiskSum.locked
#check Xinghan.Plane.Frontier.FullFan.locked
#check Xinghan.Plane.Frontier.DiskSum.rotor
#check Xinghan.Plane.Frontier.FullFan.fork_cycle
#check Xinghan.Plane.Frontier.EvenTape.five_neighbours
#check Xinghan.Plane.Frontier.FullFan.moving_star
#check Xinghan.Plane.Frontier.FullFan.deep_star
#check Xinghan.Plane.Frontier.Decade.odd_ends
#check Xinghan.Plane.Frontier.DiskSum.drift
#check Xinghan.Plane.Frontier.DiskSum.no_two
#check Xinghan.Plane.Frontier.FullFan.one_return
#check Xinghan.Plane.Frontier.EvenTape.trade
#check Xinghan.Plane.Frontier.EvenTape.three_sites
#check Xinghan.Plane.Frontier.FullFan.rest_moves_three
#check Xinghan.Plane.Frontier.FullFan.rest_anchored
#check Xinghan.Plane.Frontier.FullFan.move_single
#check Xinghan.Plane.Frontier.FullFan.free_exact
#check Xinghan.Plane.Frontier.MaximalNet.even_mass
#check Xinghan.Plane.Frontier.FullFan.odd_pair
#check Xinghan.Plane.Frontier.FullFan.shade_symm
#check Xinghan.Plane.Frontier.FullFan.shade_two
#check Xinghan.Plane.Frontier.FullFan.all_phase
#check Xinghan.Plane.Frontier.FullFan.odd_after_five
#check Xinghan.Plane.Frontier.FullFan.costs_tight
#check Xinghan.Plane.Frontier.FullFan.vol_at
#check Xinghan.Plane.Frontier.FullFan.vol_same
#check Xinghan.Plane.Frontier.FullFan.branch_sync
#check Xinghan.Plane.Frontier.FullFan.branch_five
#check Xinghan.Plane.Frontier.FullFan.five_both
#check Xinghan.Plane.Frontier.FullFan.five_primitive
#check Xinghan.Plane.Frontier.FullFan.equal_moved
#check Xinghan.Plane.Frontier.MaximalNet.dart_count
#check Xinghan.Plane.Frontier.MaximalNet.cut_edges
#check Xinghan.Plane.Frontier.FullFan.volume_step
#check Xinghan.Plane.Frontier.FullFan.signed_sum
#check Xinghan.Plane.Frontier.FullFan.signed_ten
#check Xinghan.Plane.Frontier.FullFan.return_cross
#check Xinghan.Plane.Frontier.FullFan.trace_zero
#check Xinghan.Plane.Frontier.FullFan.trace_square
#check Xinghan.Plane.Frontier.FullFan.trace_rigid
#check Xinghan.Plane.Frontier.FullFan.deep_change
#check Xinghan.Plane.Frontier.FullFan.tally_lb
#check Xinghan.Plane.Frontier.FullFan.tally_pos
#check Xinghan.Plane.Frontier.Film.splice
#check Xinghan.Plane.Frontier.DiskSum.forced_path
#check Xinghan.Plane.Frontier.FullFan.forced_path
#check Xinghan.Plane.Frontier.MirrorArrows.split_iff
#check Xinghan.Plane.Frontier.DiskSum.grid_bind
#check Xinghan.Plane.Frontier.Coiled.short_step
#check Xinghan.Plane.Frontier.ArrowWalk.odd
#check Xinghan.Plane.Frontier.DiskSum.twisted
#check Xinghan.Plane.Frontier.FullFan.twisted_run
#check Xinghan.Plane.Frontier.FullFan.two_orientations
#check Xinghan.Plane.Frontier.SingleTrack.five
#check Xinghan.Plane.Frontier.SingleTrack.alternate
#check Xinghan.Plane.Frontier.SingleTrack.shares
#check Xinghan.Plane.Frontier.SingleTrack.four
#check Xinghan.Plane.Frontier.SingleTrack.rotation
#check Xinghan.Plane.Frontier.verticalStep.rotation_iff
#check Xinghan.Plane.Frontier.stayPut.iff_cut
#check Xinghan.Plane.Frontier.stayPut.test
#check Xinghan.Plane.Frontier.FullFan.one_track
#check Xinghan.Plane.Frontier.FullFan.always_one
#check Xinghan.Plane.Frontier.MaximalNet.darts_exact
#check Xinghan.Plane.Frontier.FullFan.edge_budget
#check Xinghan.Plane.Frontier.FullFan.opposite_sums
#check Xinghan.Plane.Frontier.FullFan.all_costs
#check Xinghan.Plane.Frontier.FullFan.read_three
#check Xinghan.Plane.Frontier.indicatedMoves.quiet
#check Xinghan.Plane.Frontier.FullFan.locate
#check Xinghan.Plane.Frontier.FiveDuo.around
#check Xinghan.Plane.Frontier.FiveDuo.impossible
#check Xinghan.Plane.Frontier.FiveDuo.thin
#check Xinghan.Plane.Frontier.FullFan.no_diamond
#check Xinghan.Plane.Frontier.FullFan.no_triple_five
#check Xinghan.Plane.Frontier.FullFan.two_higher
#check Xinghan.Plane.Frontier.StarTransfer.minimum
#check Xinghan.Plane.Frontier.FullFan.star_transfer
#check Xinghan.Plane.Frontier.FullFan.twelve_moves
#check Xinghan.Plane.Frontier.FullFan.between_fives
#check Xinghan.Plane.Frontier.rimNext.six_block
#check Xinghan.Plane.Frontier.EvenTape.uncovered
#check Xinghan.Plane.Frontier.EvenTape.six_extra
#check Xinghan.Plane.Frontier.StarTransfer.seven_plus
#check Xinghan.Plane.Frontier.StarTransfer.fourteen
#check Xinghan.Plane.Frontier.StarTransfer.sixteen
#check Xinghan.Plane.Frontier.StarTransfer.tight_two
#check Xinghan.Plane.Frontier.EvenTape.sixteen_moves
#check Xinghan.Plane.Frontier.FullFan.transfer_limits
#check Xinghan.Plane.Frontier.pentagram.read
#check Xinghan.Plane.Frontier.pentagram.twice
#check Xinghan.Plane.Frontier.pentagram.interchange
#check Xinghan.Plane.Frontier.ringFills.tait
#check Xinghan.Plane.Frontier.ringFills.dichotomy
#check Xinghan.Plane.Frontier.FullFan.natural_ring
#check Xinghan.Plane.Frontier.FullFan.star_only
#check Xinghan.Plane.Frontier.portInner.unique
#check Xinghan.Plane.Frontier.portInner.step
#check Xinghan.Plane.Frontier.portOuter.step
#check Xinghan.Plane.Frontier.portTick.sealed
#check Xinghan.Plane.Frontier.DiskSum.no_star_lift
#check Xinghan.Plane.Frontier.sharedLand.twice
#check Xinghan.Plane.Frontier.landing.isolate
#check Xinghan.Plane.Frontier.landing.large
#check Xinghan.Plane.Frontier.FullFan.eight_out
#check Xinghan.Plane.Frontier.shorePairs.count
#check Xinghan.Plane.Frontier.driftEdges.translated
#check Xinghan.Plane.Frontier.FullFan.drift_signal
#check Xinghan.Plane.Frontier.FullFan.drift_six
#check Xinghan.Plane.Frontier.FullFan.drift_eight
#check Xinghan.Plane.Frontier.FullFan.clamp
#check Xinghan.Plane.Frontier.fourth_move
#check Xinghan.Plane.Frontier.Quartet.track
#check Xinghan.Plane.Frontier.Quartet.impossible
#check Xinghan.Plane.Frontier.Film.quartet
#check Xinghan.Plane.Frontier.walk_passes
#check Xinghan.Plane.Frontier.openFilms.passes
#check Xinghan.Plane.Frontier.DiskSum.passes
#check Xinghan.Plane.Frontier.FullFan.passes
#check Xinghan.Plane.Frontier.FullFan.drift_wide
#check Xinghan.Plane.Frontier.FullFan.sixty_two
#check Xinghan.Plane.Frontier.Film.gap
#check Xinghan.Plane.Frontier.walk_gap
#check Xinghan.Plane.Frontier.openFilms.inside
#check Xinghan.Plane.Frontier.DiskSum.inside
#check Xinghan.Plane.Frontier.FullFan.inside
#check Xinghan.Plane.Frontier.FullFan.two_passes
#check Xinghan.Plane.Frontier.FullFan.sixty_four
#check Xinghan.Plane.Frontier.FullFan.small_cut_sum
#check Xinghan.Plane.Frontier.readyFlag.exists_flag
#check Xinghan.Plane.Frontier.thinning_exists
#check Xinghan.Plane.Frontier.hits.adjacent
#check Xinghan.Plane.Frontier.MarkTriangle.picks
#check Xinghan.Plane.Frontier.MarkTriangle.round
#check Xinghan.Plane.Frontier.MarkTriangle.trim
#check Xinghan.Plane.Frontier.DiskSum.no_stamped
#check Xinghan.Plane.Frontier.FullFan.no_stamped
#check Xinghan.Plane.Frontier.seenAtlas.side
#check Xinghan.Plane.Frontier.DiskSum.mark_overlap
#check Xinghan.Plane.Frontier.FullFan.mark_overlap
#check Xinghan.Plane.Frontier.FullFan.second_overlap
#check Xinghan.Plane.Frontier.FullFan.late_transfer
#check Xinghan.Plane.Frontier.FullFan.three_frames
#check Xinghan.Plane.Frontier.FullFan.three_small
#check Xinghan.Plane.Frontier.FullFan.sixty_six
#check Xinghan.Plane.Frontier.quarterBeat.vacant
#check Xinghan.Plane.Frontier.startsHand.echo
#check Xinghan.Plane.Frontier.quarterBeat.charge
#check Xinghan.Plane.Frontier.quarterBeat.price
#check Xinghan.Plane.Frontier.quarterBeat.two
#check Xinghan.Plane.Frontier.FullFan.link_score
#check Xinghan.Plane.Frontier.FullFan.link_tight
#check Xinghan.Plane.Frontier.acrossMark.tick
#check Xinghan.Plane.Frontier.FullFan.wheel_cost
#check Xinghan.Plane.Frontier.FullFan.wheel_degree
#check Xinghan.Plane.Frontier.rotorAt.quarters
#check Xinghan.Plane.Frontier.MaximalNet.wheel_count
#check Xinghan.Plane.Frontier.FullFan.five_passes
#check Xinghan.Plane.Frontier.netArcs.grow
#check Xinghan.Plane.Frontier.growsFrom.count
#check Xinghan.Plane.Frontier.connected_growth
#check Xinghan.Plane.Frontier.passingArcs.total
#check Xinghan.Plane.Frontier.FullFan.pass_cost
#check Xinghan.Plane.Frontier.lostTwo.pair_bound
#check Xinghan.Plane.Frontier.FullFan.pass_sum
#check Xinghan.Plane.Frontier.FullFan.seven_passes
#check Xinghan.Plane.Frontier.FullFan.pass_limits
#check Xinghan.Plane.Frontier.heldBy.grows
#check Xinghan.Plane.Frontier.netArcs.book
#check Xinghan.Plane.Frontier.FullFan.pass_upper
#check Xinghan.Plane.Frontier.passingArcs.normal
#check Xinghan.Plane.Frontier.FullFan.pass_tree
#check Xinghan.Plane.Frontier.FullFan.pass_slots
#check Xinghan.Plane.Frontier.FullFan.pass_identity
#check Xinghan.Plane.Frontier.pairCloud.flat
#check Xinghan.Plane.Frontier.flipOne.same
#check Xinghan.Plane.Frontier.cloudSum.merge
#check Xinghan.Plane.Frontier.cloudSum.divisible
#check Xinghan.Plane.Frontier.splitsAt.times
#check Xinghan.Plane.Frontier.probeSum.divisible
#check Xinghan.Plane.Frontier.SwapFamily.divisible
#check Xinghan.Plane.Frontier.hueMinor.splits
#check Xinghan.Plane.Frontier.SwapFamily.pair_power
#check Xinghan.Plane.Frontier.legalPanel.closed
#check Xinghan.Plane.Frontier.hueMinor.denominator
#check Xinghan.Plane.Frontier.apartOver.pair
#check Xinghan.Plane.Frontier.dividesOver.product
#check Xinghan.Plane.Frontier.colourMoment.bound
#check Xinghan.Plane.Frontier.SwapFamily.short
#check Xinghan.Plane.Frontier.SwapFamily.endpoints
#check Xinghan.Plane.Frontier.colourMoment.mapped
#check Xinghan.Plane.Frontier.sampleHue.available
#check Xinghan.Plane.Frontier.SwapFamily.vanish
#check Xinghan.Plane.Frontier.SwapFamily.same_weight
#check Xinghan.Plane.Frontier.SwapFamily.below_eight
#check Xinghan.Plane.Frontier.SwapFamily.at_eight
#check Xinghan.Plane.Frontier.hueMinor.constant
#check Xinghan.Plane.Frontier.colourMoment.recover
#check Xinghan.Plane.Frontier.SwapFamily.field_vanish
#check Xinghan.Plane.Frontier.SwapFamily.field_seven
#check Xinghan.Plane.Frontier.arcPorts.size
#check Xinghan.Plane.Frontier.arcPorts.proper
#check Xinghan.Plane.Frontier.FullFan.port_size
#check Xinghan.Plane.Frontier.FullFan.seven_dots
#check Xinghan.Plane.Frontier.FullFan.eight_dots
#check Xinghan.Plane.Frontier.huePower.cube
#check Xinghan.Plane.Frontier.fiveAvoid.sum
#check Xinghan.Plane.Frontier.rimCycleOK.opens
#check Xinghan.Plane.Frontier.openSignal.decompose
#check Xinghan.Plane.Frontier.SwapFamily.five_silent
#check Xinghan.Plane.Frontier.sampleSum.raise
#check Xinghan.Plane.Frontier.sampleSum.raise_part
#check Xinghan.Plane.Frontier.dotBudget.mono
#check Xinghan.Plane.Frontier.sampleSum.detect
#check Xinghan.Plane.Frontier.sampleSum.witness
#check Xinghan.Plane.Frontier.SwapFamily.signal_iff
#check Xinghan.Plane.Frontier.SwapFamily.signal_range
#check Xinghan.Plane.Frontier.huePower.hit
#check Xinghan.Plane.Frontier.fieldMoment.insert
#check Xinghan.Plane.Frontier.fieldMoment.count
#check Xinghan.Plane.Frontier.fieldMoment.parity
#check Xinghan.Plane.Frontier.openSignal.parity
#check Xinghan.Plane.Frontier.tipCount.budget
#check Xinghan.Plane.Frontier.tipPairs.layer
#check Xinghan.Plane.Frontier.tipPairs.test
#check Xinghan.Plane.Frontier.tipCount.test
#check Xinghan.Plane.Frontier.arcPorts.palette
#check Xinghan.Plane.Frontier.arcPorts.odd
#check Xinghan.Plane.Frontier.odd_row_iff
#check Xinghan.Plane.Frontier.real_plane_of_odd_row
#check Xinghan.Plane.Frontier.FullFan.port_cycle
#check Xinghan.Plane.Frontier.FullFan.port_close
#check Xinghan.Plane.Frontier.FullFan.port_odd
#check Xinghan.Plane.Frontier.odd_five_iff
#check Xinghan.Plane.Frontier.real_plane_of_odd_five
#check Xinghan.Plane.Frontier.huePower.char
#check Xinghan.Plane.Frontier.barBox.loop
#check Xinghan.Plane.Frontier.Box2.loop_total
#check Xinghan.Plane.Frontier.spokeWeight.first
#check Xinghan.Plane.Frontier.spokeBox.total
#check Xinghan.Plane.Frontier.bandTrace.quadratic
#check Xinghan.Plane.Frontier.bandTrace.silent
#check Xinghan.Plane.Frontier.bandTrace.one
#check Xinghan.Plane.Frontier.bandLead.proper
#check Xinghan.Plane.Frontier.bandRow.total
#check Xinghan.Plane.Frontier.bandScore.zero
#check Xinghan.Plane.Frontier.bandScore.one
#check Xinghan.Plane.Frontier.bandOK.extend
#check Xinghan.Plane.Frontier.bandGraph.card
#check Xinghan.Plane.Frontier.ringProduct.total
#check Xinghan.Plane.Frontier.bandGraph.total
#check Xinghan.Plane.Frontier.localTrace.score
#check Xinghan.Plane.Frontier.bandGraph.keep
#check Xinghan.Plane.Frontier.bandGraph.transfer
#check Xinghan.Plane.Frontier.bandGraph.mute
#check Xinghan.Plane.Frontier.bandGraph.floor
#check Xinghan.Plane.Frontier.tipCount.any
#check Xinghan.Plane.Frontier.bandGraph.lifts
#check Xinghan.Plane.Frontier.bandGraph.high
#check Xinghan.Plane.Frontier.beltBase.painted
#check Xinghan.Plane.Frontier.beltAssembly.size
#check Xinghan.Plane.Frontier.aroundBelt.unbounded
#check Xinghan.Plane.Frontier.names_count
#check Xinghan.Plane.Frontier.triMap.sphere
#check Xinghan.Plane.Frontier.triMap.drawn
#check Xinghan.Plane.Frontier.floorCode.onto
#check Xinghan.Plane.Frontier.floorCode.steps
#check Xinghan.Plane.Frontier.floorCode.tied
#check Xinghan.Plane.Frontier.aroundBelt.plane
#check Xinghan.Plane.Frontier.wallMap.edges
#check Xinghan.Plane.Frontier.wallMap.signals
#check Xinghan.Plane.Frontier.wallMap.tips
#check Xinghan.Plane.Frontier.aroundBelt.single
#check Xinghan.Plane.Frontier.aroundBelt.actual
#check Xinghan.Plane.Frontier.no_row_ceiling
#check Xinghan.Plane.Frontier.no_fixed_layers
#check Xinghan.Plane.Frontier.huePower.triangle
#check Xinghan.Plane.Frontier.armFlow.polar
#check Xinghan.Plane.Frontier.armFlow.total
#check Xinghan.Plane.Frontier.spokeBox.move
#check Xinghan.Plane.Frontier.localTrace.arm
#check Xinghan.Plane.Frontier.localTrace.side
#check Xinghan.Plane.Frontier.localTrace.equal_test
#check Xinghan.Plane.Frontier.rowEdge.cut
#check Xinghan.Plane.Frontier.rowIn.join
#check Xinghan.Plane.Frontier.oneRow.sum
#check Xinghan.Plane.Frontier.beltBase.joined
#check Xinghan.Plane.Frontier.beltAssembly.sum
#check Xinghan.Plane.Frontier.beltAssembly.poles
#check Xinghan.Plane.Frontier.huePower.dual
#check Xinghan.Plane.Frontier.beltAssembly.unit
#check Xinghan.Plane.Frontier.aroundBelt.witness
#check Xinghan.Plane.Frontier.shiftTotal.start
#check Xinghan.Plane.Frontier.shiftTotal.stop
#check Xinghan.Plane.Frontier.shiftTotal.step
#check Xinghan.Plane.Frontier.shiftTotal.reduce
#check Xinghan.Plane.Frontier.fieldMoment.root
#check Xinghan.Plane.Frontier.tipCount.root
#check Xinghan.Plane.Frontier.bandGraph.root_floor
#check Xinghan.Plane.Frontier.aroundBelt.cost
#check Xinghan.Plane.Frontier.aroundBelt.minimum
#check Xinghan.Plane.Frontier.aroundBelt.minimum_actual
#check Xinghan.Plane.Frontier.arcPorts.shade_limit
#check Xinghan.Plane.Frontier.arcPorts.bounded
#check Xinghan.Plane.Frontier.shadeMix.total
#check Xinghan.Plane.Frontier.cutBound.loss
#check Xinghan.Plane.Frontier.cutBound.triple
#check Xinghan.Plane.Frontier.cutBound.flat
#check Xinghan.Plane.Frontier.cutBound.one
#check Xinghan.Plane.Frontier.cutBound.identity
#check Xinghan.Plane.Frontier.cutBound.indicator
#check Xinghan.Plane.Frontier.commonBits.colour
#check Xinghan.Plane.Frontier.arcPorts.full_bound
#check Xinghan.Plane.Frontier.arcPorts.shrink
#check Xinghan.Plane.Frontier.three_cuts_iff
#check Xinghan.Plane.Frontier.real_plane_of_three_cuts
#check Xinghan.Plane.Frontier.arcPorts.flat_weight
#check Xinghan.Plane.Frontier.dotMate.square
#check Xinghan.Plane.Frontier.cutBound.mate
#check Xinghan.Plane.Frontier.cutBound.parities
#check Xinghan.Plane.Frontier.cutBound.low_mate
#check Xinghan.Plane.Frontier.arcPorts.twins
#check Xinghan.Plane.Frontier.signRow.ortho
#check Xinghan.Plane.Frontier.signScan.triple
#check Xinghan.Plane.Frontier.cutBound.joint
#check Xinghan.Plane.Frontier.cubeTotal.joint
#check Xinghan.Plane.Frontier.cutBound.cube
#check Xinghan.Plane.Frontier.cutBound.positive
#check Xinghan.Plane.Frontier.cube_goal_iff
#check Xinghan.Plane.Frontier.real_plane_of_cube
#check Xinghan.Plane.Frontier.signRow.near
#check Xinghan.Plane.Frontier.signScan.near
#check Xinghan.Plane.Frontier.signScan.fiber
#check Xinghan.Plane.Frontier.markCube.read
#check Xinghan.Plane.Frontier.markCube.bound
#check Xinghan.Plane.Frontier.markCube.detect
#check Xinghan.Plane.Frontier.posShade.cube
#check Xinghan.Plane.Frontier.markCube.floor
#check Xinghan.Plane.Frontier.markCube.forced
#check Xinghan.Plane.Frontier.cutBound.one_left
#check Xinghan.Plane.Frontier.CriticalNet.one_bad
#check Xinghan.Plane.Frontier.MaximalNet.cut_repair
#check Xinghan.Plane.Frontier.cutRepair.move
#check Xinghan.Plane.Frontier.cutRepair.finish
#check Xinghan.Plane.Frontier.MaximalNet.unavoidable
#check Xinghan.Plane.Frontier.cutRepair.side
#check Xinghan.Plane.Frontier.shadeTips.contract
#check Xinghan.Plane.Frontier.shadeTips.loss
#check Xinghan.Plane.Frontier.cutMaxOn.opposite
#check Xinghan.Plane.Frontier.singleError.put
#check Xinghan.Plane.Frontier.singleError.control
#check Xinghan.Plane.Frontier.singleError.reach
#check Xinghan.Plane.Frontier.MaximalNet.two_cuts
#check Xinghan.Plane.Frontier.MaximalNet.chosen
#check Xinghan.Plane.Frontier.missedOnly.card
#check Xinghan.Plane.Frontier.missedOnly.slide
#check Xinghan.Plane.Frontier.hingeSlice.four
#check Xinghan.Plane.Frontier.hingeSlice.full
#check Xinghan.Plane.Frontier.hingeSlice.best
#check Xinghan.Plane.Frontier.MaximalNet.equal_four
#check Xinghan.Plane.Frontier.MaximalNet.equal_choices
#check Xinghan.Plane.Frontier.MaximalNet.site
#check Xinghan.Plane.Frontier.branchBit.one
#check Xinghan.Plane.Frontier.cutRepair.across
#check Xinghan.Plane.Frontier.flankRow.fixed
#check Xinghan.Plane.Frontier.missedOnly.flank
#check Xinghan.Plane.Frontier.hingeSlice.unlinked
#check Xinghan.Plane.Frontier.CutSite.quarter
#check Xinghan.Plane.Frontier.fixedRows.along
#check Xinghan.Plane.Frontier.missedOnly.lock
#check Xinghan.Plane.Frontier.hingeSlice.half
#check Xinghan.Plane.Frontier.CutSite.other
#check Xinghan.Plane.Frontier.CutSite.tilt
#check Xinghan.Plane.Frontier.CutSite.finish
#check Xinghan.Plane.Frontier.triMass.outside
#check Xinghan.Plane.Frontier.triMass.single
#check Xinghan.Plane.Frontier.pairedLinks.dual
#check Xinghan.Plane.Frontier.pairedLinks.join
#check Xinghan.Plane.Frontier.CutSite.exact_test
#check Xinghan.Plane.Frontier.CutSite.consistent
#check Xinghan.Plane.Frontier.cutWall.total
#check Xinghan.Plane.Frontier.maximalBits.wall
#check Xinghan.Plane.Frontier.maximalBits.not_twice
#check Xinghan.Plane.Frontier.cutWall.partition
#check Xinghan.Plane.Frontier.cutWall.one
#check Xinghan.Plane.Frontier.cutRepair.odd_wall
#check Xinghan.Plane.Frontier.fieldVote.total
#check Xinghan.Plane.Frontier.fieldVote.second
#check Xinghan.Plane.Frontier.fieldVote.third
#check Xinghan.Plane.Frontier.wallErrors.flip
#check Xinghan.Plane.Frontier.cutWall.votes
#check Xinghan.Plane.Frontier.wallErrors.count
#check Xinghan.Plane.Frontier.loneChoice.max
#check Xinghan.Plane.Frontier.cutWall.sum
#check Xinghan.Plane.Frontier.cutWall.detect
#check Xinghan.Plane.Frontier.cutWall.exists_lone
#check Xinghan.Plane.Frontier.cutWall.agree
#check Xinghan.Plane.Frontier.fixedRows.path
#check Xinghan.Plane.Frontier.fixedRows.chosen
#check Xinghan.Plane.Frontier.fixedRows.power
#check Xinghan.Plane.Frontier.cutWall.power
#check Xinghan.Plane.Frontier.cutWall.star
#check Xinghan.Plane.Frontier.arcPorts.wall_count
#check Xinghan.Plane.Frontier.arcPorts.wall_test
#check Xinghan.Plane.Frontier.five_wall_iff
#check Xinghan.Plane.Frontier.real_plane_of_five_walls
#check Xinghan.Plane.Frontier.fixedRows.valid
#check Xinghan.Plane.Frontier.parityPile.top
#check Xinghan.Plane.Frontier.parityPile.half
#check Xinghan.Plane.Frontier.parityPile.whole
#check Xinghan.Plane.Frontier.allEven.ratio
#check Xinghan.Plane.Frontier.allEven.four
#check Xinghan.Plane.Frontier.CutSite.even_test
#check Xinghan.Plane.Frontier.CutSite.even_path
#check Xinghan.Plane.Frontier.allEven.regions
#check Xinghan.Plane.Frontier.CutSite.component_test
#check Xinghan.Plane.Frontier.MaximalNet.odd_component
#check Xinghan.Plane.Frontier.FlatPrint.both
#check Xinghan.Plane.Frontier.FlatPrint.cut
#check Xinghan.Plane.Frontier.FlatPrint.parity
#check Xinghan.Plane.Frontier.FlatPrint.quiet
#check Xinghan.Plane.Frontier.FlatPrint.perfect
#check Xinghan.Plane.Frontier.FlatPrint.cover
#check Xinghan.Plane.Frontier.auxSignal.integral
#check Xinghan.Plane.Frontier.FlatPrint.complete
#check Xinghan.Plane.Frontier.FlatPrint.equivalent
#check Xinghan.Plane.Frontier.FlatPrint.euler
#check Xinghan.Plane.Frontier.trim_leaf_bound
#check Xinghan.Plane.Frontier.FlatPrint.cubic
#check Xinghan.Plane.Frontier.arcPorts.first_bit
#check Xinghan.Plane.Frontier.arcPorts.components
#check Xinghan.Plane.Frontier.rowSolutions.power
#check Xinghan.Plane.Frontier.arcPorts.clean
#check Xinghan.Plane.Frontier.arcPorts.total_rows
#check Xinghan.Plane.Frontier.arcPorts.clean_test
#check Xinghan.Plane.Frontier.even_region_iff
#check Xinghan.Plane.Frontier.real_plane_of_even_regions
#check Xinghan.Plane.Frontier.cutSign.mix
#check Xinghan.Plane.Frontier.switchSum.vanish
#check Xinghan.Plane.Frontier.switchSum.value
#check Xinghan.Plane.Frontier.switchSum.nonnegative
#check Xinghan.Plane.Frontier.evenTrace.total
#check Xinghan.Plane.Frontier.evenTrace.positive
#check Xinghan.Plane.Frontier.arcPorts.trace
#check Xinghan.Plane.Frontier.fixedRows.wall
#check Xinghan.Plane.Frontier.evenTrace.flow
#check Xinghan.Plane.Frontier.fixedRows.complement
#check Xinghan.Plane.Frontier.fixedRows.size
#check Xinghan.Plane.Frontier.loopMass.symm
#check Xinghan.Plane.Frontier.loopValue.split
#check Xinghan.Plane.Frontier.loopValue.minus
#check Xinghan.Plane.Frontier.arcPorts.loop_minus
#check Xinghan.Plane.Frontier.arcPorts.loop_cube
#check Xinghan.Plane.Frontier.loop_minus_iff
#check Xinghan.Plane.Frontier.real_plane_of_loop_minus
#check Xinghan.Plane.Frontier.canSend.grow
#check Xinghan.Plane.Frontier.reachesFrom.full
#check Xinghan.Plane.Frontier.bestDemand.exists_best
#check Xinghan.Plane.Frontier.bestDemand.no_sink
#check Xinghan.Plane.Frontier.bestDemand.slack
#check Xinghan.Plane.Frontier.UnitStream.lower_cut
#check Xinghan.Plane.Frontier.bestDemand.upper_cut
#check Xinghan.Plane.Frontier.stream_minimax
#check Xinghan.Plane.Frontier.missedDemand.zero
#check Xinghan.Plane.Frontier.fitsCuts.iff
#check Xinghan.Plane.Frontier.sameEnds.parity
#check Xinghan.Plane.Frontier.sameEnds.label
#check Xinghan.Plane.Frontier.pairDrive.exact
#check Xinghan.Plane.Frontier.UnitStream.perfect
#check Xinghan.Plane.Frontier.UnitStream.contains
#check Xinghan.Plane.Frontier.signLoad.fixed
#check Xinghan.Plane.Frontier.signLoad.exists_sign
#check Xinghan.Plane.Frontier.signed_cut_iff
#check Xinghan.Plane.Frontier.real_plane_of_signed_cuts
#check Xinghan.Plane.Frontier.UnitStream.reserve_zero
#check Xinghan.Plane.Frontier.shortByOne.defect
#check Xinghan.Plane.Frontier.shortByOne.block
#check Xinghan.Plane.Frontier.shortByOne.pass
#check Xinghan.Plane.Frontier.shortByOne.minimum
#check Xinghan.Plane.Frontier.oneBarrier.nested
#check Xinghan.Plane.Frontier.oneBarrier.ends
#check Xinghan.Plane.Frontier.turnPair.defect
#check Xinghan.Plane.Frontier.turnPair.test
#check Xinghan.Plane.Frontier.shortByOne.reverse
#check Xinghan.Plane.Frontier.shortByOne.exchange
#check Xinghan.Plane.Frontier.restCap.single
#check Xinghan.Plane.Frontier.shortByOne.returning
#check Xinghan.Plane.Frontier.oneBarrier.only
#check Xinghan.Plane.Frontier.oneOff.two
#check Xinghan.Plane.Frontier.openPairFlow.plug
#check Xinghan.Plane.Frontier.hueStep.live
#check Xinghan.Plane.Frontier.FlatPrint.split_site
#check Xinghan.Plane.Frontier.FlatPrint.steady
#check Xinghan.Plane.Frontier.FlatPrint.open_pair
#check Xinghan.Plane.Frontier.FlatPrint.clipped
#check Xinghan.Plane.Frontier.FlatPrint.single
#check Xinghan.Plane.Frontier.FlatPrint.excluded
#check Xinghan.Plane.Frontier.FlatPrint.near
#check Xinghan.Plane.Frontier.FlatPrint.two_cuts
#check Xinghan.Plane.Frontier.FlatPrint.one_loss
#check Xinghan.Plane.Frontier.FlatPrint.no_bridge
#check Xinghan.Plane.Frontier.FlatPrint.all_near
#check Xinghan.Plane.Frontier.near_every_iff
#check Xinghan.Plane.Frontier.real_plane_of_near_every
#check Xinghan.Plane.Frontier.oneOff.target
#check Xinghan.Plane.Frontier.crestOrder.along
#check Xinghan.Plane.Frontier.oneOff.potential
#check Xinghan.Plane.Frontier.oneOff.descend
#check Xinghan.Plane.Frontier.crestHeight.mono
#check Xinghan.Plane.Frontier.ridgeShift.load
#check Xinghan.Plane.Frontier.ridgeShift.bounded
#check Xinghan.Plane.Frontier.oneOff.repair
#check Xinghan.Plane.Frontier.oneOff.dual
#check Xinghan.Plane.Frontier.openPairFlow.crest
#check Xinghan.Plane.Frontier.FlatPrint.lift_follow
#check Xinghan.Plane.Frontier.FlatPrint.crest
#check Xinghan.Plane.Frontier.FlatPrint.cyclic_iff
#check Xinghan.Plane.Frontier.FlatPrint.sign_cycle
#check Xinghan.Plane.Frontier.FlatPrint.match_cycle
#check Xinghan.Plane.Frontier.FlatPrint.solo
#check Xinghan.Plane.Frontier.copyOn.fault
#check Xinghan.Plane.Frontier.copyOn.success
#check Xinghan.Plane.Frontier.twinChoice.breaks
#check Xinghan.Plane.Frontier.twinChoice.iff
#check Xinghan.Plane.Frontier.CriticalNet.all_arcs
#check Xinghan.Plane.Frontier.CriticalNet.every_step
#check Xinghan.Plane.Frontier.copyOn.transfer
#check Xinghan.Plane.Frontier.soloPaint.four_period
#check Xinghan.Plane.Frontier.edits.unchanged
#check Xinghan.Plane.Frontier.closestSolo.obtain_pair
#check Xinghan.Plane.Frontier.closestSolo.through
#check Xinghan.Plane.Frontier.soloPaint.force_inside
#check Xinghan.Plane.Frontier.closestSolo.exact_region
#check Xinghan.Plane.Frontier.closestSolo.strong
#check Xinghan.Plane.Frontier.soloPaint.join
#check Xinghan.Plane.Frontier.closestSolo.cost
#check Xinghan.Plane.Frontier.reserve_by_closure
#check Xinghan.Plane.Frontier.closestSolo.reserve
#check Xinghan.Plane.Frontier.closestSolo.cycles
#check Xinghan.Plane.Frontier.rimCycleOK.unique_colour
#check Xinghan.Plane.Frontier.FullFan.single_gap
#check Xinghan.Plane.Frontier.freeSpoke.colour
#check Xinghan.Plane.Frontier.FullFan.splice_iff
#check Xinghan.Plane.Frontier.splice_iff
#check Xinghan.Plane.Frontier.real_plane_of_splice
#check Xinghan.Plane.Frontier.closestSolo.other
#check Xinghan.Plane.Frontier.soloPaint.alternate
#check Xinghan.Plane.Frontier.closestSolo.reserve_other
#check Xinghan.Plane.Frontier.closestSolo.pay_cycle
#check Xinghan.Plane.Frontier.gains.departure
#check Xinghan.Plane.Frontier.gains.no_jump
#check Xinghan.Plane.Frontier.closestSolo.to_agreement
#check Xinghan.Plane.Frontier.closestSolo.detour
#check Xinghan.Plane.Frontier.gridPick.proper
#check Xinghan.Plane.Frontier.gridPick.colour
#check Xinghan.Plane.Frontier.gridOrbit.outside
#check Xinghan.Plane.Frontier.gridOrbit.small
#check Xinghan.Plane.Frontier.gridOrbit.tall
#check Xinghan.Plane.Frontier.gridMatch.exists_match
#check Xinghan.Plane.Frontier.closestSolo.block_at
#check Xinghan.Plane.Frontier.gridMatch.avoid
#check Xinghan.Plane.Frontier.closestSolo.two_colours
#check Xinghan.Plane.Frontier.closestSolo.away_marks
#check Xinghan.Plane.Frontier.gridPick.isolate
#check Xinghan.Plane.Frontier.gridMatch.of_no_isolated
#check Xinghan.Plane.Frontier.isolatedPair.blocks_match
#check Xinghan.Plane.Frontier.isolatedPair.iff
#check Xinghan.Plane.Frontier.isolatedPair.ring
#check Xinghan.Plane.Frontier.nearTriangle.no_isolated
#check Xinghan.Plane.Frontier.nearTriangle.always
#check Xinghan.Plane.Frontier.edgeFree.cut
#check Xinghan.Plane.Frontier.fanFrame.of_maximal
#check Xinghan.Plane.Frontier.edgeFree.small
#check Xinghan.Plane.Frontier.closestSolo.swap_bound
#check Xinghan.Plane.Frontier.closestSolo.three_swaps
#check Xinghan.Plane.Frontier.closestSolo.many_fixed
#check Xinghan.Plane.Frontier.closestSolo.fixed_edge
#check Xinghan.Plane.Frontier.closestSolo.rigid
#check Xinghan.Plane.Frontier.closestSolo.decode
#check Xinghan.Plane.Frontier.closestSolo.third
#check Xinghan.Plane.Frontier.fillsTriangles.star
#check Xinghan.Plane.Frontier.fillsTriangles.all
#check Xinghan.Plane.Frontier.closestSolo.no_third
#check Xinghan.Plane.Frontier.closestSolo.exact_marks
#check Xinghan.Plane.Frontier.closestSolo.reselect
#check Xinghan.Plane.Frontier.closestSolo.recover
#check Xinghan.Plane.Frontier.closestSolo.first_spot
#check Xinghan.Plane.Frontier.borderSpot.two
#check Xinghan.Plane.Frontier.borderSpot.read
#check Xinghan.Plane.Frontier.borderSpot.both_ways
#check Xinghan.Plane.Frontier.closestSolo.absent
#check Xinghan.Plane.Frontier.closestSolo.force_swap
#check Xinghan.Plane.Frontier.twoOutside.rigid
#check Xinghan.Plane.Frontier.closestSolo.outside
#check Xinghan.Plane.Frontier.closestSolo.inside
#check Xinghan.Plane.Frontier.closestSolo.binary_fill
#check Xinghan.Plane.Frontier.closestSolo.exchange
#check Xinghan.Plane.Frontier.closestSolo.exterior_iff
#check Xinghan.Plane.Frontier.closestSolo.two_fills
#check Xinghan.Plane.Frontier.closestSolo.third_outside
#check Xinghan.Plane.Frontier.isolatedPair.flip
#check Xinghan.Plane.Frontier.nearStrip.pairs
#check Xinghan.Plane.Frontier.nearStrip.odd
#check Xinghan.Plane.Frontier.ApexRim.circle_step
#check Xinghan.Plane.Frontier.FullFan.around
#check Xinghan.Plane.Frontier.twoCorners.of_critical
#check Xinghan.Plane.Frontier.isolatedPair.side_lengths
#check Xinghan.Plane.Frontier.isolatedPair.degree_parity
#check Xinghan.Plane.Frontier.gridMatch.mixed_parity
#check Xinghan.Plane.Frontier.closestSolo.both
#check Xinghan.Plane.Frontier.closestSolo.both_cost
#check Xinghan.Plane.Frontier.pairedMask.mirror
#check Xinghan.Plane.Frontier.soloPaint.switch
#check Xinghan.Plane.Frontier.pairedMask.distinct
#check Xinghan.Plane.Frontier.closestSolo.balance
#check Xinghan.Plane.Frontier.paySites.identity
#check Xinghan.Plane.Frontier.winSites.identity
#check Xinghan.Plane.Frontier.closestSolo.charge
#check Xinghan.Plane.Frontier.closestSolo.cut_bound
#check Xinghan.Plane.Frontier.closestSolo.synchronize
#check Xinghan.Plane.Frontier.sheetArc.mask
#check Xinghan.Plane.Frontier.sheetArc.sync
#check Xinghan.Plane.Frontier.closestSolo.barrier
#check Xinghan.Plane.Frontier.closestSolo.cross
#check Xinghan.Plane.Frontier.closestSolo.cross_full
#check Xinghan.Plane.Frontier.closestSolo.cross_no_ties
#check Xinghan.Plane.Frontier.closestSolo.cross_many
#check Xinghan.Plane.Frontier.siteTest.cover
#check Xinghan.Plane.Frontier.siteCover.iff
#check Xinghan.Plane.Frontier.bids.wins
#check Xinghan.Plane.Frontier.splitRead.pays
#check Xinghan.Plane.Frontier.closestSolo.routes
#check Xinghan.Plane.Frontier.pairedMask.base
#check Xinghan.Plane.Frontier.winSites.routed
#check Xinghan.Plane.Frontier.winSites.debit
#check Xinghan.Plane.Frontier.routesWith.bound
#check Xinghan.Plane.Frontier.routesAll.iff
#check Xinghan.Plane.Frontier.closestSolo.all_routes
#check Xinghan.Plane.Frontier.sheetArc.project
#check Xinghan.Plane.Frontier.sheetArc.read_walk
#check Xinghan.Plane.Frontier.closestSolo.period
#check Xinghan.Plane.Frontier.layerLock.or_colour
#check Xinghan.Plane.Frontier.routesWith.drop_ties
#check Xinghan.Plane.Frontier.closestSolo.period_locked
#check Xinghan.Plane.Frontier.Lap.divides
#check Xinghan.Plane.Frontier.closestSolo.clock_or_colour
#check Xinghan.Plane.Frontier.closestSolo.odd_walk
#check Xinghan.Plane.Frontier.panelFill.preserves
#check Xinghan.Plane.Frontier.panelFill.refill
#check Xinghan.Plane.Frontier.panelFill.distinct
#check Xinghan.Plane.Frontier.panelFill.off
#check Xinghan.Plane.Frontier.panelFill.edits_on
#check Xinghan.Plane.Frontier.panelFill.cancel
#check Xinghan.Plane.Frontier.closestSolo.panel_bound
#check Xinghan.Plane.Frontier.closestSolo.split_lower
#check Xinghan.Plane.Frontier.closestSolo.split_minimum
#check Xinghan.Plane.Frontier.enoughSplits.none_iff
#check Xinghan.Plane.Frontier.overlayColour.iff
#check Xinghan.Plane.Frontier.closestSolo.from_overlay
#check Xinghan.Plane.Frontier.closestSolo.drop_colour
#check Xinghan.Plane.Frontier.closestSolo.retarget
#check Xinghan.Plane.Frontier.closestSolo.move
#check Xinghan.Plane.Frontier.closestSolo.leave
#check Xinghan.Plane.Frontier.closestSolo.enter
#check Xinghan.Plane.Frontier.splitCost.boundary
#check Xinghan.Plane.Frontier.panelFill.contacts
#check Xinghan.Plane.Frontier.closestSolo.boundary
#check Xinghan.Plane.Frontier.closestSolo.split_contact
#check Xinghan.Plane.Frontier.closestSolo.single_contact
#check Xinghan.Plane.Frontier.closestSolo.triple_at
#check Xinghan.Plane.Frontier.edgeBest.obtain_pair
#check Xinghan.Plane.Frontier.edgeBest.fixed
#check Xinghan.Plane.Frontier.edgeBest.mirror
#check Xinghan.Plane.Frontier.edgeBest.panel
#check Xinghan.Plane.Frontier.edgeBest.minimum
#check Xinghan.Plane.Frontier.edgeBest.overlay
#check Xinghan.Plane.Frontier.edgeBest.raw_bound
#check Xinghan.Plane.Frontier.edgeBest.bound_locked
#check Xinghan.Plane.Frontier.edgeBest.discount
#check Xinghan.Plane.Frontier.freeBound.routes
#check Xinghan.Plane.Frontier.freeRoutes.bound
#check Xinghan.Plane.Frontier.freeBound.cut
#check Xinghan.Plane.Frontier.freeBound.cross
#check Xinghan.Plane.Frontier.edgeBest.routes
#check Xinghan.Plane.Frontier.freeArc.spatial
#check Xinghan.Plane.Frontier.freeArc.clock
#check Xinghan.Plane.Frontier.freeBound.period
#check Xinghan.Plane.Frontier.edgeBest.all_periods
#check Xinghan.Plane.Frontier.edgeBest.odd
#check Xinghan.Plane.Frontier.forwardReads.mem
#check Xinghan.Plane.Frontier.freeBound.count
#check Xinghan.Plane.Frontier.edgeBest.count
#check Xinghan.Plane.Frontier.outFrom.here
#check Xinghan.Plane.Frontier.backInto.here
#check Xinghan.Plane.Frontier.outFrom.keeps
#check Xinghan.Plane.Frontier.backInto.keeps
#check Xinghan.Plane.Frontier.freeBound.region
#check Xinghan.Plane.Frontier.freeBound.ends
#check Xinghan.Plane.Frontier.gate_cuts
#check Xinghan.Plane.Frontier.freeBound.three
#check Xinghan.Plane.Frontier.freeBound.direct
#check Xinghan.Plane.Frontier.freeBound.sum_cuts
#check Xinghan.Plane.Frontier.byLayer.step
#check Xinghan.Plane.Frontier.byLayer.merge
#check Xinghan.Plane.Frontier.byLayer.once
#check Xinghan.Plane.Frontier.freeBound.unmet_sum
#check Xinghan.Plane.Frontier.layerWalk.parity
#check Xinghan.Plane.Frontier.freeBound.depth
#check Xinghan.Plane.Frontier.freeBound.budget
#check Xinghan.Plane.Frontier.edgeBest.budget
#check Xinghan.Plane.Frontier.copyOn.valid
#check Xinghan.Plane.Frontier.recolour_legal
#check Xinghan.Plane.Frontier.rimReach.keeps
#check Xinghan.Plane.Frontier.rimRoute.iff
#check Xinghan.Plane.Frontier.FullFan.path_or_fill
#check Xinghan.Plane.Frontier.FullFan.path_of_relabel
#check Xinghan.Plane.Frontier.rimRoute.alone
#check Xinghan.Plane.Frontier.rimRoute.same
#check Xinghan.Plane.Frontier.rimLocked.alone
#check Xinghan.Plane.Frontier.rimLocked.swap
#check Xinghan.Plane.Frontier.rimLocked.all_read
#check Xinghan.Plane.Frontier.FullFan.locked_or_fill
#check Xinghan.Plane.Frontier.underThread.walk
#check Xinghan.Plane.Frontier.underThread.complete
#check Xinghan.Plane.Frontier.FullFan.threads_meet
#check Xinghan.Plane.Frontier.onThread.swaps
#check Xinghan.Plane.Frontier.fourHeld.disagree
#check Xinghan.Plane.Frontier.FullFan.thread_conflict
#check Xinghan.Plane.Frontier.heldTail.mirror
#check Xinghan.Plane.Frontier.tailIndex
#check Xinghan.Plane.Frontier.heldTail.full
#check Xinghan.Plane.Frontier.heldTail.distinct
#check Xinghan.Plane.Frontier.heldTail.separate
#check Xinghan.Plane.Frontier.heldTail.doubled
#check Xinghan.Plane.Frontier.heldTail.solo
#check Xinghan.Plane.Frontier.heldTail.sides
#check Xinghan.Plane.Frontier.heldTail.off_rim
#check Xinghan.Plane.Frontier.FullFan.thread_away
#check Xinghan.Plane.Frontier.FullFan.thread_moves
#check Xinghan.Plane.Frontier.FullFan.tail_or_fill
#check Xinghan.Plane.Frontier.FullFan.port_inj
#check Xinghan.Plane.Frontier.FullFan.port_shift
#check Xinghan.Plane.Frontier.FullFan.one_on_rim
#check Xinghan.Plane.Frontier.FullFan.only_one
#check Xinghan.Plane.Frontier.edgeLegal.change
#check Xinghan.Plane.Frontier.FullFan.sight
#check Xinghan.Plane.Frontier.FullFan.sight_critical
#check Xinghan.Plane.Frontier.alwaysSees.unique
#check Xinghan.Plane.Frontier.forcesHere.complete
#check Xinghan.Plane.Frontier.alwaysSees.iff
#check Xinghan.Plane.Frontier.keepsArcs.except_root
#check Xinghan.Plane.Frontier.forcesHere.loop
#check Xinghan.Plane.Frontier.forcesHere.iff
#check Xinghan.Plane.Frontier.loopAtAll.iff
#check Xinghan.Plane.Frontier.away_from_root
#check Xinghan.Plane.Frontier.loopAtAll.section_path
#check Xinghan.Plane.Frontier.loopAtAll.directions
#check Xinghan.Plane.Frontier.two_name_map
#check Xinghan.Plane.Frontier.loopAtAll.arbitrary
#check Xinghan.Plane.Frontier.FullFan.every_loop
#check Xinghan.Plane.Frontier.FullFan.deleted_route
#check Xinghan.Plane.Frontier.twoRoom.enter
#check Xinghan.Plane.Frontier.twoRoom.can_choose
#check Xinghan.Plane.Frontier.twoRoom.iff
#check Xinghan.Plane.Frontier.FullFan.two_free
#check Xinghan.Plane.Frontier.sideRoom.in_disk
#check Xinghan.Plane.Frontier.twoRoom.out_disk
#check Xinghan.Plane.Frontier.FullFan.room_iff
#check Xinghan.Plane.Frontier.FullFan.from_room
#check Xinghan.Plane.Frontier.FullFan.no_room
#check Xinghan.Plane.Frontier.signs_of_side_room
#check Xinghan.Plane.Frontier.real_plane_of_side_room
