import ElevenSide

/-!
# 全图共用的空间分区与第七时刻的读数

删除固定 BC 顶点后，给可从 r 到达的区域取真值。
在 AD 上，空间分区与时间同侧性不同的分量全部自由。
因此可以在同一份着色中同时反转它们。每条交界边上所有
第三点的第七时刻读数都用相同的区域符号还原。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Shadow.Seat
open Xinghan.Kempe (Walk Link Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b y z u w : V}
  {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

def Setup.sideChange (P : Setup G v x l f c) (σ : Bits G v x l c) (i : K G v x l c) :=
  ∃ u, i.val u ∧ mask c u ≠ (f B).1 ∧ ¬ (P.alignedAt σ u ↔ P.rSide u)

noncomputable def Setup.resetSide (P : Setup G v x l f c) (σ : Bits G v x l c) : Bits G v x l c :=
  fun i => if P.sideChange σ i then !(σ i) else σ i

theorem Setup.sideChange_iff (P : Setup G v x l f c) (hs : P.live σ)
    (ad : mask c u ≠ (f B).1) (tagged : tag (cut G v).edge (lanePin x l) c u = some i) :
    P.sideChange σ i ↔ ¬ (P.alignedAt σ u ↔ P.rSide u) := by
  have mu := (tag_mem_iff i u).mp tagged
  refine ⟨?_,fun h => ⟨u,mu,ad,h⟩⟩
  rintro ⟨w,mw,aw,h⟩
  obtain ⟨o,_,e⟩ := i.property
  rw [e] at mu mw
  have uw := (Reduction.reverse_walk mu).append mw
  have same : P.alignedAt σ u ↔ P.alignedAt σ w :=
    ⟨fun j => P.ad_sync hs ad j uw,fun j => P.ad_sync hs aw j (Reduction.reverse_walk uw)⟩
  rw [same,P.region_same (P.pass_reach (.inl ad) uw)]
  exact h

theorem Setup.reset_bc (P : Setup G v x l f c) (σ : Bits G v x l c) (m : i ∈ P.bc) :
    P.resetSide σ i = σ i := by
  have no : ¬ P.sideChange σ i := by
    rintro ⟨u,h,ad,_⟩
    exact ad (P.bc_member m h)
  exact ite_eq_right no

theorem Setup.reset_eq (P : Setup G v x l f c) (hs : P.live σ)
    (ad : mask c u ≠ (f B).1) (m : u ∈ l) :
    P.start (P.resetSide σ) u = P.start σ u ↔ (P.alignedAt σ u ↔ P.rSide u) := by
  cases mark : tag (cut G v).edge (lanePin x l) c u with
  | none => exact iff_of_true (P.locked mark) (P.side_locked hs ad m mark)
  | some i =>
    rw [P.bit_eq mark]
    by_cases h : P.sideChange σ i
    · have := (P.sideChange_iff hs ad mark).mp h
      simp [Setup.resetSide,h,this]
    · have := not_not.mp (mt (P.sideChange_iff hs ad mark).mpr h)
      exact iff_of_true (ite_eq_right h) this

theorem Setup.reset_seven (P : Setup G v x l f c) (hs : P.live σ)
    (ad : mask c u ≠ (f B).1) (m : u ∈ l) :
    P.start (P.resetSide σ) u = f D ↔ (P.rSide u ↔ Ten.stamp (P.history σ u) 7) := by
  have e := P.reset_eq hs ad m
  unfold Setup.alignedAt at e
  rw [P.initial_d hs] at e
  have ne : f A ≠ f D := fun e => nomatch P.chart.separate e
  have old := P.ad_two ad σ
  have new := P.ad_two ad (P.resetSide σ)
  grind only

theorem Setup.reset_neighbor (P : Setup G v x l f c) (hs : P.live σ)
    (my : P.owner y = some i) (mz : P.owner z = some i)
    (zu : (cut G v).edge z u) (outside : P.owner u ≠ some i) :
    P.start (P.resetSide σ) u = f D ↔ (P.rSide y ↔ Ten.stamp (P.history σ u) 7) := by
  have ad : mask c u ≠ (f B).1 := fun h => outside (P.owners_along mz zu h)
  rw [P.region_same ((P.pass_inside my mz).step (.inl zu) (.inl ad))]
  exact P.reset_seven hs ad (P.finite.2 _ _ zu).2

end Xinghan.Joint
