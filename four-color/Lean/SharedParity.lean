import SharedJoint

/-!
# 沿第五步的一条路同时比较两份回返

同一分量中的两个顶点在中间截面要么都换向，要么都保向。
若起点和终点对一个指定角的读数都相同，四边表的净量因而只能变号，
不能在零与一个非零单位之间切换。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {σ τ : Bits G v x l c} {i : K G v x l c} {fs : List (Ten.Face V)}

theorem Setup.agree_seven (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (ab : P.collar i a b) (start : P.start τ a = P.start σ a) (last : P.last τ a = P.last σ a)
    (a0 : stamp (P.history σ a) 0) (a7 : stamp (P.history σ a) 7) :
    stamp (P.history τ a) 0 ∧ stamp (P.history τ a) 7 := by
  have p0 := (P.initial_d ht).mpr (start.trans ((P.initial_d hs).mp a0))
  have stay := P.ad_stay ht ab
  rw [last,start,P.ad_stay hs ab,P.last_hit hs ht (P.finite.2 _ _ ab.2.2.1).1] at stay
  refine ⟨p0,?_⟩
  by_cases h : Fixed.runHit G v x f (P.half τ) 4 a
  · exact ((stay.mp (iff_of_true (iff_of_true a0 a7) h)).mpr h).mp p0
  · apply byContradiction
    intro n
    exact h ((stay.mpr (iff_of_false (fun eq => n (eq.mp p0)) h)).mp (iff_of_true a0 a7))

theorem Setup.mid_parity (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (ab : P.collar i a b) (de : P.collar i d e) (div : P.divided σ a b d e)
    (way : Reach (cut G v).edge (P.half σ) a d) :
    P.atThree τ a - P.atThree τ d = P.atThree σ a - P.atThree σ d ∨
    P.atThree τ a - P.atThree τ d = -(P.atThree σ a - P.atThree σ d) := by
  have ha := P.mid_three hs ab
  have hd := P.mid_three hs de
  have mid := div.2.2.2.2.1
  have agree := P.middle_agree hs ht (P.half_mask ht hs) (tag_eq (lanePin x l) way)
  have colors {u z} (r : P.collar i u z)
      (m : stamp (P.history σ u) 3 ∨ stamp (P.history σ u) 4) :
      P.half τ u = f B ∨ P.half τ u = f C := by
    apply Fixed.two_in_one_bit (f B) (f C) (P.half τ u) (fun h => nomatch P.chart.separate h) P.pair
    exact (congrFun (P.half_mask ht hs) u).trans ((P.mid_bit hs r).mp m)
  have x₁ := colors ab (mid.imp And.left And.left)
  have x₂ := colors de (mid.imp And.right And.right).symm
  have ne : f B ≠ f C := fun h => nomatch P.chart.separate h
  rw [P.flag_read ht ab,P.flag_read ht de,P.flag_read hs ab,P.flag_read hs de]
  by_cases eq : P.half σ a = P.half τ a
  · left
    simp [Setup.cFlag,eq,agree.mp eq]
  · right
    have diff := mt agree.mpr eq
    rcases mid with ⟨m,n⟩|⟨m,n⟩
    · have s := ha.1.mp m
      have t := hd.2.mp n
      have r := x₁.resolve_right (fun h => eq (s.trans h.symm))
      have u := x₂.resolve_left (fun h => diff (t.trans h.symm))
      simp [Setup.cFlag,s,t,r,u,ne]
    · have s := ha.2.mp m
      have t := hd.1.mp n
      have r := x₁.resolve_left (fun h => eq (s.trans h.symm))
      have u := x₂.resolve_right (fun h => diff (t.trans h.symm))
      simp [Setup.cFlag,s,t,r,u,ne]

theorem Setup.ring_parity (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (R : P.ring fs i a b d e)
    (div : P.divided σ a b d e)
    (start : P.start τ a = P.start σ a) (last : P.last τ a = P.last σ a)
    (way : Reach (cut G v).edge (P.half σ) a d) :
    P.net fs τ i = P.net fs σ i ∨ P.net fs τ i = -P.net fs σ i := by
  obtain ⟨ab,bd,de,ea⟩ := P.ring_edges surface R
  obtain ⟨a0,a7⟩ := P.agree_seven hs ht ab start last div.1 div.2.1
  have mid := div.2.2.2.2.1
  have ma := mid.imp And.left And.left
  have md := (mid.imp And.right And.right).symm
  have pull {u z} (r : P.collar i u z) (g : stamp (P.history σ u) 3 ∨ stamp (P.history σ u) 4) :
      stamp (P.history τ u) 3 ∨ stamp (P.history τ u) 4 := by
    rw [P.mid_bit ht r,← P.half_mask hs ht]
    exact (P.mid_bit hs r).mp g
  have eq (u) (m : u ∈ l) : P.hitFour τ u = P.hitFour σ u := by
    simp only [Setup.hitFour,P.half_hit ht hs m]
  rw [P.ring_sum ht surface R,P.linear_ring ht ab bd de ea a0 a7 (pull ab ma) (pull de md),
    P.ring_sum hs surface R,P.linear_ring hs ab bd de ea div.1 div.2.1 ma md,
    eq b (P.finite.2 _ _ bd.2.2.1).1,eq e (P.finite.2 _ _ ea.2.2.1).1]
  rcases P.mid_parity hs ht ab de div way with h | h
  · left; rw [h]
  · right; rw [h,Int.mul_neg,Int.neg_mul]

theorem Setup.pinned_parity (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (R : P.ring fs i a b d e)
    (div : P.divided σ a b d e) (mark : tag (cut G v).edge (lanePin x l) c a = none)
    (way : Reach (cut G v).edge (P.half σ) a d) :
    P.net fs τ i = P.net fs σ i ∨ P.net fs τ i = -P.net fs σ i := by
  refine P.ring_parity hs ht surface R div (P.locked mark) ?_ way
  rw [← P.out_exact ht,← P.out_exact hs]
  exact P.locked mark

end Xinghan.Joint
