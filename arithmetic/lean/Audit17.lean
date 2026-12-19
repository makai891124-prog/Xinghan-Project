import Compression
import TwinCore
import TwinDrift
import TwinEnergy
import TwinFinal
import TwinShare
import EdgeCounts
import EdgeWeights
import Entries
import ExactPrice
import LucasRows
import MinimumTwelve
import NoEleven
import OptimalLock
import RowCert
import SignLock
import SmallAxis
import TwelveCut
import TwelveWitness
import IsolatedWindow

#print axioms Xinghan.Compression.projection_square
#print axioms Xinghan.Compression.pair_sq
#print axioms Xinghan.Compression.rank_one_floor
#print axioms Xinghan.Compression.midpoint_error
#print axioms Xinghan.Compression.compression_three
#print axioms Xinghan.Compression.complement
#print axioms Xinghan.Compression.compress_sum
#print axioms Xinghan.Compression.no_three
#print axioms Xinghan.TwinGate.minimal
#print axioms Xinghan.TwinGate.private_parent
#print axioms Xinghan.TwinGate.clash
#print axioms Xinghan.TwinGate.pay
#print axioms Xinghan.TwinGate.strip
#print axioms Xinghan.TwinGate.remaining
#print axioms Xinghan.TwinGate.finite_cover
#print axioms Xinghan.TwinGate.bridge
#print axioms Xinghan.TwinGate.inward
#print axioms Xinghan.TwinGate.forbidden_progression
#print axioms Xinghan.TwinGate.shortfall
#print axioms Xinghan.TwinGate.no_active
#print axioms Xinghan.TwinGate.isolation
#print axioms Xinghan.TwinGate.isolated_bridge
#print axioms Xinghan.TwinGate.band
#print axioms Xinghan.TwinGate.inject
#print axioms Xinghan.TwinGate.restricted
#print axioms Xinghan.TwinGate.total
#print axioms Xinghan.TwinGate.total_energy
#print axioms Xinghan.TwinGate.independent
#print axioms Xinghan.TwinGate.productive
#print axioms Xinghan.TwinGate.shortcut
#print axioms Xinghan.TwinGate.actual_diff
#print axioms Xinghan.TwinGate.alone
#print axioms Xinghan.TwinGate.paired
#print axioms Xinghan.TwinGate.share_bridge
#print axioms Xinghan.TwinGate.trivial_thin
#print axioms Xinghan.TwinGate.am
#print axioms Xinghan.TwinGate.blocked
#print axioms Xinghan.TwinGate.active_dark
#print axioms Xinghan.TwinGate.nonterminal
#print axioms Xinghan.TwinGate.equal_valid
#print axioms Xinghan.TwinGate.payment
#print axioms Xinghan.TwinGate.grow
#print axioms Xinghan.TwinGate.extinct
#print axioms Xinghan.TwinGate.all_reached
#print axioms Xinghan.Twelve.upper
#print axioms Xinghan.Twelve.lower_four
#print axioms Xinghan.Twelve.lower_three
#print axioms Xinghan.Twelve.profile
#print axioms Xinghan.Twelve.expand
#print axioms Xinghan.Twelve.pointwise
#print axioms Xinghan.Twelve.attain
#print axioms Xinghan.Twelve.plain
#print axioms Xinghan.Twelve.entry0
#print axioms Xinghan.Twelve.entry1
#print axioms Xinghan.Twelve.entry2
#print axioms Xinghan.Twelve.entry3
#print axioms Xinghan.Twelve.entry4
#print axioms Xinghan.Twelve.entry5
#print axioms Xinghan.Twelve.entry6
#print axioms Xinghan.Twelve.entry7
#print axioms Xinghan.Twelve.entry8
#print axioms Xinghan.Twelve.entry9
#print axioms Xinghan.Twelve.entry10
#print axioms Xinghan.Twelve.entry11
#print axioms Xinghan.Twelve.best_allowed
#print axioms Xinghan.Twelve.at1
#print axioms Xinghan.Twelve.at733
#print axioms Xinghan.Twelve.at739
#print axioms Xinghan.Twelve.at751
#print axioms Xinghan.Twelve.at821
#print axioms Xinghan.Twelve.at1399
#print axioms Xinghan.Twelve.at1423
#print axioms Xinghan.Twelve.at1451
#print axioms Xinghan.Twelve.at601793
#print axioms Xinghan.Twelve.at554989
#print axioms Xinghan.Twelve.at541687
#print axioms Xinghan.Twelve.at550483
#print axioms Xinghan.Twelve.at606719
#print axioms Xinghan.Twelve.at616571
#print axioms Xinghan.Twelve.equality
#print axioms Xinghan.Twelve.prime733
#print axioms Xinghan.Twelve.prime739
#print axioms Xinghan.Twelve.prime751
#print axioms Xinghan.Twelve.prime821
#print axioms Xinghan.Twelve.prime1399
#print axioms Xinghan.Twelve.prime1423
#print axioms Xinghan.Twelve.prime1451
#print axioms Xinghan.Twelve.prime344590237
#print axioms Xinghan.Twelve.prime351370727
#print axioms Xinghan.Twelve.prime357399071
#print axioms Xinghan.Twelve.prime609013771
#print axioms Xinghan.Twelve.prime665779043
#print axioms Xinghan.Twelve.prime676590281
#print axioms Xinghan.Twelve.prime682128287
#print axioms Xinghan.Twelve.prime356880069311
#print axioms Xinghan.Twelve.prime362551289369
#print axioms Xinghan.Twelve.prime367156286579
#print axioms Xinghan.Twelve.prime409723134413
#print axioms Xinghan.Twelve.prime499998699671
#print axioms Xinghan.Twelve.prime499999455479
#print axioms Xinghan.Twelve.prime499999566113
#print axioms Xinghan.Twelve.prime499999694009
#print axioms Xinghan.Twelve.prime499999782341
#print axioms Xinghan.Twelve.prime499999938707
#print axioms Xinghan.Twelve.prime499999965629
#print axioms Xinghan.Twelve.prime666011504723
#print axioms Xinghan.Twelve.lower
#print axioms Xinghan.Twelve.example_full
#print axioms Xinghan.Twelve.exact_minimum
#print axioms Xinghan.Twelve.eleven
#print axioms Xinghan.Lock.columns
#print axioms Xinghan.Lock.tight
#print axioms Xinghan.Twelve.row
#print axioms Xinghan.Lock.sums
#print axioms Xinghan.Lock.difference
#print axioms Xinghan.Lock.lock
#print axioms Xinghan.Lock.half_odd
#print axioms Xinghan.Lock.grid
#print axioms Xinghan.Lock.coarse
#print axioms Xinghan.Lock.small_axis
#print axioms Xinghan.Twelve.price
#print axioms Xinghan.Twelve.corner
#print axioms Xinghan.Twelve.stationary
#print axioms Xinghan.Twelve.members
#print axioms Xinghan.Twelve.signed
#print axioms Xinghan.Twelve.sample_cost
#print axioms Xinghan.Twelve.sample_card
#print axioms Xinghan.Isolated.one_col
#print axioms Xinghan.Isolated.eval
#print axioms Xinghan.Isolated.isolated_zero
#print axioms Xinghan.Isolated.neighboring_bound
