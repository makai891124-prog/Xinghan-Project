import SharedRing
import SharedHit
import SharedOnto

/-!
# 一次定向，比较不同起点

所有受阻初态的第五步第一位分组相同，末次根分量也相同。
四边净量非零时，这就选定了初始 D 对角线。反向选择整片为零。
若该对角线固定到边界，所有初态的净量服从同一条线性差分公式。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph Supports cut DoubleUse)
open Xinghan.Shadow (Seat Ink Chart)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Two)
open Xinghan.BitFiber
open Xinghan.Fixed (Wheel Good Stuck5 back5 lanePin laneSupport switchCube)
open Xinghan.Twin (K)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {u z : V}

variable {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i : K G v x l c}

open Xinghan.Flux (Surface)
variable {fs : List (Ten.Face V)} {L : List (K G v x l c)}
  {j : K G v x l c}

open Xinghan.Ten (Time Stamp stamp Sparse Avoid Pair Clock recent Follows)
variable {y r w : V} {U W X Y Z : Stamp}

variable {a b d e : V}


theorem Setup.five_color_at (P : Setup G v x l f c) (h : P.live σ) (_m : u ∈ l) :
    f (P.history σ u 5) = P.half σ u := by
  obtain ⟨hd,sd⟩ := P.half_valid h
  exact Fixed.role5_spec P.wheel hd (Twin.chart_of_same P.chart sd) h.2 0 (by decide) u

theorem Setup.mid_three (P : Setup G v x l f c) (h : P.live σ)
    (r : P.collar i u z) :
    (stamp (P.history σ u) 3 ↔ P.half σ u = f C) ∧
    (stamp (P.history σ u) 4 ↔ P.half σ u = f B) := by
  rw [← P.five_color_at h (P.finite.2 _ _ r.2.2.1).1]
  have k := (P.collar_clock h r).marks 3
  exact ⟨k.1.symm.trans ⟨congrArg f,fun e => P.chart.separate e⟩,
    k.2.symm.trans ⟨congrArg f,fun e => P.chart.separate e⟩⟩

theorem Setup.mid_bit (P : Setup G v x l f c) (h : P.live σ)
    (r : P.collar i u z) :
    (stamp (P.history σ u) 3 ∨ stamp (P.history σ u) 4) ↔
    mask (P.half σ) u = (f B).1 := by
  rw [(P.mid_three h r).1,(P.mid_three h r).2]
  refine ⟨?_,fun e => (Fixed.two_in_one_bit (f B) (f C) (P.half σ u) (fun k => nomatch P.chart.separate k)
    P.pair e).symm⟩
  exact fun k => k.elim (fun e => (congrArg Prod.fst e).trans P.pair.symm)
    (fun e => congrArg Prod.fst e)

theorem Setup.initial_d (P : Setup G v x l f c) (h : P.live σ) :
    stamp (P.history σ u) 0 ↔ P.start σ u = f D := by
  have eq : f (P.history σ u 0) = P.start σ u := P.history_ink h 0 (by decide) _
  rw [← eq]
  exact ⟨congrArg f,fun e => P.chart.separate e⟩

/-- 旋转一次会交换两条对角线。第五步共同分组禁止两种定向都出现非零净量。 -/
theorem Setup.freeze_diagonal (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (R : P.ring fs i a b d e)
    (div : P.divided σ a b d e) (flip : P.start τ a ≠ P.start σ a) : P.net fs τ i = 0 := by
  obtain ⟨ab,bd,_⟩ := P.ring_edges surface R
  have no : ¬ stamp (P.history τ a) 0 :=
    fun t => flip ((P.initial_d ht |>.mp t).trans ((P.initial_d hs).mp div.1).symm)
  have b0 := (Ten.zero_edge (P.collar_pair ht ab) (P.collar_avoid ht ab)
    (P.collar_avoid ht bd)).resolve_left no
  apply byContradiction
  intro nz
  obtain ⟨_,_,_,_,mid,_⟩ := P.ring_divided ht surface (P.rotate_ring R) nz b0
  have bc := (P.mid_bit ht bd).mp (mid.imp And.left And.left)
  rw [← P.half_mask hs ht] at bc
  have off := div.2.2.2.2.2.1
  exact ((P.mid_bit hs bd).mpr bc).elim off.1 off.2

theorem Setup.hold_zero (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (R : P.ring fs i a b d e)
    (div : P.divided σ a b d e) {k : K G v x l c}
    (mark : tag (cut G v).edge (lanePin x l) c a = some k) :
    k ∉ P.bc ∧ ∀ τ, ReturnOrder.Frozen P.bc (toggleAt k σ) τ → P.live τ → P.net fs τ i = 0 := by
  obtain ⟨off,swapped⟩ := P.ad_key (P.ring_edges surface R).1.1 mark
  refine ⟨off,fun τ fr ht => P.freeze_diagonal hs ht surface R div ?_⟩
  rw [(P.bit_eq mark).mpr (fr _ off)]
  exact swapped σ

theorem Setup.locked (P : Setup G v x l f c)
    (mark : tag (cut G v).edge (lanePin x l) c a = none) :
    P.start σ a = P.start τ a := by simp [Setup.start,realize,mark,BitFiber.read]

theorem Setup.locked_seven (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (ab : P.collar i a b) (mark : tag (cut G v).edge (lanePin x l) c a = none)
    (a0 : stamp (P.history σ a) 0) (a7 : stamp (P.history σ a) 7) :
    stamp (P.history τ a) 0 ∧ stamp (P.history τ a) 7 := by
  have fixed (s) (h : P.live s) : P.last s a = P.start s a := by
    rw [← P.out_exact h]; exact P.locked mark
  have p0 := (P.initial_d ht).mpr ((P.locked mark).trans ((P.initial_d hs).mp a0))
  have hit := ((P.ad_stay hs ab).mp (fixed σ hs)).mp (iff_of_true a0 a7)
  have pass := (P.last_hit hs ht (P.finite.2 _ _ ab.2.2.1).1).mp hit
  exact ⟨p0,(((P.ad_stay ht ab).mp (fixed τ ht)).mpr pass).mp p0⟩

theorem Setup.constant_cut (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (R : P.ring fs i a b d e)
    (div : P.divided σ a b d e) (mark : tag (cut G v).edge (lanePin x l) c a = none) :
    P.net fs τ i = 5 * (P.atThree τ a - P.atThree τ d) *
      (P.hitFour σ b - P.hitFour σ e) := by
  obtain ⟨ab,bd,de,ea⟩ := P.ring_edges surface R
  obtain ⟨sa,s7,_,_,mid,_⟩ := div
  obtain ⟨a0,a7⟩ := P.locked_seven hs ht ab mark sa s7
  have pull {u z} (r : P.collar i u z) (g : stamp (P.history σ u) 3 ∨ stamp (P.history σ u) 4) :
      stamp (P.history τ u) 3 ∨ stamp (P.history τ u) 4 := by
    rw [P.mid_bit ht r,← P.half_mask hs ht]
    exact (P.mid_bit hs r).mp g
  rw [P.ring_sum ht surface R,P.linear_ring ht ab bd de ea a0 a7
    (pull ab (mid.imp And.left And.left)) (pull de (mid.imp And.right And.right).symm)]
  have eq (u) (m : u ∈ l) : P.hitFour τ u = P.hitFour σ u := by
    simp only [Setup.hitFour,P.half_hit ht hs m]
  rw [eq b (P.finite.2 _ _ bd.2.2.1).1,eq e (P.finite.2 _ _ ea.2.2.1).1]

end Xinghan.Joint
