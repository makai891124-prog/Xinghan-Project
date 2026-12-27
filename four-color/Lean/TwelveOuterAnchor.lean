import TwelveOuterBudget

/-! AD 第三点在两个方向下共同的时间约束。 -/
namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp Time Clock Avoid Face Edge)
open Xinghan.ReturnOrder (Frozen)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e u z w y : V}
  {P : Setup G v x l f c} {σ τ ρ : Bits G v x l c} {i : K G v x l c}
  {fs : List (Ten.Face V)}


theorem Setup.read_anchor (P : Setup G v x l f c) (hs : P.live σ)
    (go : P.out σ i ≠ σ i) (db : P.collar i d b) (my : P.owner y = some i)
    (dy : (cut G v).edge d y) (yb : (cut G v).edge y b)
    (d0 : stamp (P.history σ d) 0)
    (old : readableFace (stamp (P.history σ b)) (stamp (P.history σ d))) :
    P.start σ y = f C ↔ mask (P.half σ) y = (f B).1 := by
  have bd := P.collar_symm db
  have m := (P.finite.2 _ _ dy).2
  have ends := P.tri_ends hs my m
  rw [ite_eq_right go] at ends
  rw [P.fifth_bc hs m,old _ _ (P.tri_windows hs bd yb dy)
    (P.tri_one hs bd yb ((P.collar_pair hs db).1 0 d0)) ends]
  have t : f (P.history σ y 0) = P.start σ y := P.history_ink hs 0 (by decide) _
  rw [← t]
  exact ⟨fun h => P.chart.separate h,congrArg _⟩

theorem Setup.turned_pole (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (db : P.collar i d b) (my : P.owner y = some i)
    (dy : (cut G v).edge d y) (yb : (cut G v).edge y b)
    (d0 : stamp (P.history σ d) 0) (t0 : stamp (P.history τ d) 0)
    (off : ¬ P.alignedAt σ d) (on' : P.alignedAt τ d) :
    P.drift σ d b = 0 := by
  have bd := P.collar_symm db
  have rev : ¬ P.moveEvent σ b d := fun h => (P.collar_pair hs db).1 0 d0 h.1
  suffices ¬ P.moveEvent σ d b by simp [Setup.drift,off,Setup.flow,unitOf,this,rev]
  intro ev
  have ad := ((P.center_iff hs db).mp (P.event_center hs bd ev)).2
  have bc := (P.mid_bit hs bd).mp (.inl ev.2.2.2)
  have t7 := on'.mp t0
  rw [P.half_mask hs ht] at ad bc
  have old := P.event_marks_inside hs bd ev my yb dy
  rw [P.half_mask hs ht] at old
  have ne : P.start σ y ≠ P.start τ y := mt (P.bit_eq (P.owner_tag my).2).mp diff
  have cs := P.start_inside my σ
  have ct := P.start_inside my τ
  have ny : ¬ P.faith τ y := by
    unfold Setup.faith
    rw [← P.pole_mark ht db.1 t0 ad dy]
    grind only
  obtain ⟨s1,s4,_⟩ := P.anti_slot ht db my dy yb t0 ad bc ny
  have fresh : P.start τ y = f C ↔ mask (P.half τ) y = (f B).1 := by
    have nw := (P.collar_clock ht bd).sparse
    have nt := (P.collar_clock ht db).sparse
    have s0 := (P.collar_pair ht db).1 0 t0
    have s7 := (P.collar_pair ht db).1 7 t7
    have s3 : ¬ stamp (P.history τ b) 3 := (nw 1 s1).2
    have s2 : ¬ stamp (P.history τ b) 2 := (nw 1 s1).1
    have s5 : ¬ stamp (P.history τ b) 5 := (nw 4 s4).1
    have s6 : ¬ stamp (P.history τ b) 6 := (nw 4 s4).2
    obtain ⟨t3,t4⟩ := not_or.mp (mt (P.mid_bit ht db).mp ad)
    have t1 : ¬ stamp (P.history τ d) 1 := (nt 0 t0).1
    have t2 : ¬ stamp (P.history τ d) 2 := (nt 0 t0).2
    have t5 : ¬ stamp (P.history τ d) 5 := fun w => (nt 5 w).2 t7
    have t6 : ¬ stamp (P.history τ d) 6 := fun w => (nt 6 w).1 t7
    obtain ⟨s8,s9⟩ := P.collar_avoid ht bd
    obtain ⟨t8,t9⟩ := P.collar_avoid ht db
    refine P.read_anchor ht go' db my dy yb t0 ?_
    intro Y c w o k
    unfold checkWindows at w
    simp [s0,s1,s2,s3,s4,s5,s6,s7,t0,t1,t2,t3,t4,t5,t6,t7,s8,s9,t8,t9] at w
    unfold turnsAt at k
    grind only
  grind only

theorem Setup.four_foot (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (db : P.collar i d b) (my : P.owner y = some i)
    (dy : (cut G v).edge d y) (yb : (cut G v).edge y b)
    (d0 : stamp (P.history σ d) 0) (t0 : stamp (P.history τ d) 0)
    (b7 : stamp (P.history σ b) 7) (z7 : stamp (P.history τ b) 7)
    (off : mask (P.half σ) b ≠ (f B).1)
    (d4 : stamp (P.history σ d) 4) :
    stamp (P.history σ b) 1 ∧ P.faith σ y ∧ stamp (P.history τ b) 1 ∧ ¬ P.faith τ y := by
  have bd := P.collar_symm db
  have m := P.across_step hs go db d0 b7
  have n := P.across_step ht go' db t0 z7
  have miss := off
  rw [P.half_mask hs ht] at miss
  obtain ⟨b3,b4⟩ := not_or.mp (mt (P.mid_bit hs bd).mp off)
  obtain ⟨z3,z4⟩ := not_or.mp (mt (P.mid_bit ht bd).mp miss)
  have d3 : ¬ stamp (P.history σ d) 3 := fun p => (m.left 3 p).1 d4
  have d5 : ¬ stamp (P.history σ d) 5 := (m.left 4 d4).1
  have d6 : ¬ stamp (P.history σ d) 6 := (m.left 4 d4).2
  have b2 := mt m.gate.1 d3
  have b1 := Ten.first_window m.left m.pair m.zero d3 b2 b3
  have b5 : ¬ stamp (P.history σ b) 5 := fun k => (m.right 5 k).2 b7
  have z5 : ¬ stamp (P.history τ b) 5 := fun k => (n.right 5 k).2 z7
  have pp := (P.corner_hit hs bd b3 b4).2.mpr (iff_of_false b2 b5)
  have hit := (P.half_hit hs ht (P.finite.2 _ _ yb).2).mp pp
  have z2 := mt ((P.corner_hit ht bd z3 z4).2.mp hit).mp z5
  have anc : P.start σ y = f C ↔ mask (P.half σ) y = (f B).1 := by
    refine P.read_anchor hs go db my dy yb d0 ?_
    intro Y c w o k
    refine old_read w k o (.inl ⟨?_,?_⟩)
    · intro t
      simpa [b1,b2,b3,b4,or_comm] using Ten.seven_shape m.right m.rv m.off0 m.seven t
    · intro t
      simpa [d3,d4,d5,d6] using Ten.zero_shape m.left m.lu m.zero m.off7 t
  have mem := (P.finite.2 _ _ dy).2
  have left : P.faith σ y := by
    unfold Setup.faith
    rw [anc,P.fifth_bc hs mem]
    have w := P.tri_windows hs bd yb dy
    unfold checkWindows at w
    grind only
  refine ⟨b1,left,?_⟩
  have ne : P.start σ y ≠ P.start τ y := mt (P.bit_eq (P.owner_tag my).2).mp diff
  have cs := P.start_inside my σ
  have ct := P.start_inside my τ
  have right : ¬ P.faith τ y := by
    have rr : mask (P.half τ) y = (f B).1 ↔ ¬ stamp (P.history τ y) 2 := by
      rw [P.fifth_bc ht mem]
      have w := P.tri_windows ht bd yb dy
      unfold checkWindows at w
      grind only
    unfold Setup.faith
    rw [← rr,← P.half_mask hs ht]
    grind only
  refine ⟨?_,right⟩
  have start : P.start τ y = f C ↔ P.history τ y 0 = C := by
    have h : f (P.history τ y 0) = P.start τ y := P.history_ink ht 0 (by decide) y
    rw [← h]
    exact ⟨fun h => P.chart.separate h,congrArg _⟩
  have w := P.tri_windows ht bd yb dy
  have k := P.tri_ends ht my mem
  rw [ite_eq_right go'] at k
  have o := P.tri_one ht bd yb n.off0
  have z0 := n.off0
  unfold checkWindows at w
  unfold turnsAt at k
  unfold Setup.faith at right
  grind only

end Xinghan.Joint
