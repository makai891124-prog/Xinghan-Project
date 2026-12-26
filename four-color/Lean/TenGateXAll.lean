import TenGateX

/-!
# 一份五步受阻记录钉住所有同边界实现的横向分量

q、s 各有一个邻点在第五时刻离开原分组。任何跨块交换都须
恰好覆盖差异集，而这两个不变的边界点就会同时阻挡交换。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Two Link Walk switchAt)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit Stuck5 Good)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i : K G v x l c}
  {fs : List (Ten.Face V)}

/-- 一份五步受阻记录就排除整个纤维中任意两份实现之间的单步跨块。 -/
theorem Setup.stuck_no_cross (P : Setup G v x l f c) {d : V → Color}
    (hd : Good G v d) (same : Same (lanePin x l) c d) (jam : Stuck5 G v x f d) :
    ¬ Crosses (cut G v).edge (lanePin x l) c := by
  let z := Fixed.back5 G v x f d l
  have ch := Twin.chart_of_same P.chart same
  obtain ⟨u,su,hb⟩ := Twin.old_b_neighbor hd ch jam
  obtain ⟨w,qw,hc⟩ := Twin.old_c_neighbor hd ch jam
  have du : mask z u ≠ mask d u :=
    Twin.loses_neighbor P.wheel P.finite hd ch P.pair jam su hb
  have dw : mask z w ≠ mask d w :=
    Twin.loses_q_neighbor P.wheel P.finite hd ch P.pair jam qw hc
  obtain ⟨hz,sz⟩ := Fixed.back5_valid P.wheel P.finite hd ch jam
  have fix : Same (lanePin x l) c z := fun j h => (sz j h).trans (same j h)
  obtain ⟨m,n,two⟩ := P.masks
  have binary : TwoMasks (cut G v).edge (lanePin x l) c (mask d) (mask z) := by
    rcases two.sides hd same hz fix (fun h => du (congrFun h.symm u)) with ⟨e,g⟩|⟨e,g⟩
    · change mask z = n at g
      rw [e,g]
      exact two
    · change mask z = m at g
      intro t ok st
      rw [e,g,or_comm]
      exact two t ok st
  rintro ⟨r,t,sr,step,diff⟩
  obtain ⟨_,a,b,ab,_,outside⟩ := binary.crossing_pair sr step diff
  have rim (j : Seat) : mask d (x j) = mask z (x j) :=
    congrArg Prod.fst (sz _ (.inr ⟨j,rfl⟩)).symm
  have offB := outside _ _ (Ne.symm dw) (rim Seat.q) (.inr qw)
  have offC := outside _ _ (Ne.symm du) (rim Seat.s) (.inr su)
  have rb : r (x Seat.q) = f B := (sr _ (.inr ⟨_,rfl⟩)).trans (P.chart.read Seat.q)
  have rc : r (x Seat.s) = f C := (sr _ (.inr ⟨_,rfl⟩)).trans (P.chart.read Seat.s)
  have neq : f B ≠ f C := fun h => nomatch P.chart.separate h
  have first : a.1 ≠ (f B).1 := by
    intro eq
    rcases Fixed.two_in_one_bit _ _ a neq P.pair eq with p|p
    · exact offB (.inl (rb.trans p.symm))
    · exact offC (.inl (rc.trans p.symm))
  have second : b.1 ≠ (f B).1 := by
    intro eq
    rcases Fixed.two_in_one_bit _ _ b neq P.pair eq with p|p
    · exact offB (.inr (rb.trans p.symm))
    · exact offC (.inr (rc.trans p.symm))
  exact ab ((Bool.eq_not_of_ne first).trans (Bool.eq_not_of_ne second).symm)

/-- 任意一份同边界合法着色的每个横向二色分量都接触固定边界。 -/
theorem Setup.all_pinned (P : Setup G v x l f c) (hs : P.live σ)
    {d : V → Color} (hd : Good G v d) (same : Same (lanePin x l) c d) : P.crossPinned d := by
  have s := valid (pin := lanePin x l) P.proper σ
  apply (P.cross_pinned_iff hd).mpr
  intro z step
  exact byContradiction fun ne => P.stuck_no_cross s.1 s.2.1 hs.1 ⟨_,_,same,step,ne⟩

theorem Setup.last_pinned (P : Setup G v x l f c) (hs : P.live σ) :
    P.crossPinned (P.last σ) :=
  P.all_pinned hs (P.return_cell hs).1 (P.return_cell hs).2.1

/-- 允许任意多步固定边界的单分量翻动，恰好能走到同一分组的全部实现。 -/
theorem Setup.access_same_mask (P : Setup G v x l f c) (hs : P.live σ)
    {d z : V → Color} (hd : Good G v d) (sd : Same (lanePin x l) c d)
    (hz : Good G v z) (sz : Same (lanePin x l) c z) :
    Chain (cut G v).edge (Actual (cut G v).edge (lanePin x l)) d z ↔ mask d = mask z := by
  obtain ⟨_,_,two⟩ := P.masks
  have s := valid (pin := lanePin x l) P.proper σ
  rw [two.access_iff (Fixed.laneSupport x l) hd sd hz sz,
    or_iff_left (P.stuck_no_cross s.1 s.2.1 hs.1)]

end Xinghan.Joint
