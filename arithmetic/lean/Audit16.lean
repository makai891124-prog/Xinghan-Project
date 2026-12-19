import Accessory
import Selberg
import PeakArea
import PeakBill
import PeakDensity
import PeakLabels
import PeakMerges
import PeakTest
import PeakWindows
import RootCode
import BandGap
import BandMove
import Even128
import EvenFaces
import FiftyAverage
import FiftyLimit
import FiftyRows
import FiftyShare
import HiddenFaces
import ParentUnion
import TwoTones

#print axioms Xinghan.Accessory.density_sq
#print axioms Xinghan.Accessory.interference
#print axioms Xinghan.Accessory.zero_state
#print axioms Xinghan.Accessory.fee_bound
#print axioms Xinghan.Accessory.incompatible
#print axioms Xinghan.Selberg.entry
#print axioms Xinghan.Selberg.diagonalize
#print axioms Xinghan.Selberg.normalized
#print axioms Xinghan.Absorb.reuse
#print axioms Xinghan.Absorb.window
#print axioms Xinghan.Absorb.resident
#print axioms Xinghan.Absorb.separated
#print axioms Xinghan.Absorb.area
#print axioms Xinghan.Absorb.charge
#print axioms Xinghan.Absorb.reached
#print axioms Xinghan.Absorb.bm
#print axioms Xinghan.Absorb.split_total
#print axioms Xinghan.Absorb.count
#print axioms Xinghan.Absorb.peak_bound
#print axioms Xinghan.Absorb.sparse
#print axioms Xinghan.Absorb.scarce
#print axioms Xinghan.Absorb.thin
#print axioms Xinghan.Absorb.success
#print axioms Xinghan.Absorb.Link.trans
#print axioms Xinghan.Absorb.Link.symm
#print axioms Xinghan.Absorb.Link.mono
#print axioms Xinghan.Absorb.Link.starts
#print axioms Xinghan.Absorb.Link.carry
#print axioms Xinghan.Absorb.link_zero
#print axioms Xinghan.Absorb.subpath
#print axioms Xinghan.Absorb.least
#print axioms Xinghan.Absorb.Low.root
#print axioms Xinghan.Absorb.Low.earlier
#print axioms Xinghan.Absorb.Touch.lt
#print axioms Xinghan.Absorb.Touch.join
#print axioms Xinghan.Absorb.fixed
#print axioms Xinghan.Absorb.rule
#print axioms Xinghan.Absorb.Death.root
#print axioms Xinghan.Absorb.Death.unique
#print axioms Xinghan.Absorb.Root.quiet
#print axioms Xinghan.Absorb.Root.lost
#print axioms Xinghan.Absorb.forever
#print axioms Xinghan.Absorb.full
#print axioms Xinghan.Absorb.initial_segment
#print axioms Xinghan.Absorb.merge_iff
#print axioms Xinghan.Absorb.Merge.fails
#print axioms Xinghan.Absorb.propagate
#print axioms Xinghan.Absorb.stable
#print axioms Xinghan.Absorb.confluence
#print axioms Xinghan.Absorb.first
#print axioms Xinghan.Absorb.no_roots
#print axioms Xinghan.Absorb.bridge
#print axioms Xinghan.Absorb.mark_eq
#print axioms Xinghan.Absorb.assign
#print axioms Xinghan.Absorb.near_count
#print axioms Xinghan.Absorb.stamp
#print axioms Xinghan.Absorb.Code.occ_le
#print axioms Xinghan.Absorb.Code.mass
#print axioms Xinghan.Absorb.Code.new_count
#print axioms Xinghan.Absorb.Code.into_old
#print axioms Xinghan.Absorb.Code.mismatch
#print axioms Xinghan.Absorb.Code.encode
#print axioms Xinghan.Absorb.Code.extract
#print axioms Xinghan.Absorb.Code.fiber
#print axioms Xinghan.Absorb.Code.perm
#print axioms Xinghan.Absorb.Code.energy_bound
#print axioms Xinghan.Absorb.Code.compression
#print axioms Xinghan.Move.pointwise
#print axioms Xinghan.Move.aligned
#print axioms Xinghan.Move.gap
#print axioms Xinghan.Move.small_effective
#print axioms Xinghan.Move.frozen_gap
#print axioms Xinghan.Move.widths
#print axioms Xinghan.Move.reflects
#print axioms Xinghan.Move.reflected_sum
#print axioms Xinghan.Move.inside
#print axioms Xinghan.Move.vacant
#print axioms Xinghan.Move.tail
#print axioms Xinghan.Move.transfer
#print axioms Xinghan.EvenFaces.size
#print axioms Xinghan.EvenFaces.scalar
#print axioms Xinghan.EvenFaces.weighted
#print axioms Xinghan.EvenFaces.in_face
#print axioms Xinghan.EvenFaces.real_rows
#print axioms Xinghan.EvenFaces.within_protocol
#print axioms Xinghan.EvenFaces.triangle
#print axioms Xinghan.EvenFaces.signed
#print axioms Xinghan.EvenFaces.charge
#print axioms Xinghan.Fifty.average
#print axioms Xinghan.EvenFaces.average
#print axioms Xinghan.Tones.price
#print axioms Xinghan.Tones.admissible
#print axioms Xinghan.Tones.all_rows
#print axioms Xinghan.Tones.fewer_than_fifty
#print axioms Xinghan.Fifty.cancel
#print axioms Xinghan.Fifty.signed
#print axioms Xinghan.Fifty.size
#print axioms Xinghan.Fifty.scalar
#print axioms Xinghan.Fifty.weighted
#print axioms Xinghan.Fifty.in_face
#print axioms Xinghan.Fifty.real_rows
#print axioms Xinghan.Fifty.share
#print axioms Xinghan.Fifty.bank
#print axioms Xinghan.Tones.of_even
#print axioms Xinghan.Tones.even_limit
#print axioms Xinghan.Absorb.retained
#print axioms Xinghan.Absorb.pool
#print axioms Xinghan.Absorb.exact_bill
#print axioms Xinghan.Absorb.combined
#print axioms Xinghan.Absorb.no_room
#print axioms Xinghan.Tones.one
#print axioms Xinghan.Tones.pair_fee
#print axioms Xinghan.Tones.two
#print axioms Xinghan.Tones.three
#print axioms Xinghan.Tones.cheap
#print axioms Xinghan.Tones.small
#print axioms Xinghan.Tones.missing
#print axioms Xinghan.Tones.complete
