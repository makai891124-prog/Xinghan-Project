import ThirteenSixLaw

/-!
# 把面上的单步界接回实际图

外圈所有边均按原边权的六倍计。分量附近用每个点的同一份两列读数。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}


def Panel.touches (P : Panel G v x l f c) (j : K G v x l c) (t : Face V) :=
  P.onBit j t.1 ∨ P.onBit j t.2.1 ∨ P.onBit j t.2.2

noncomputable def Panel.star (P : Panel G v x l f c) (j : K G v x l c) (fs : List (Face V)) :=
  fs.filter (fun t => decide (P.touches j t))

noncomputable def Panel.sixEdge (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (j : K G v x l c) (φ : α → Bits G v x l c) (a b : V) :=
  if P.onBit j a ∨ P.onBit j b
  then (P.slice Q φ a).edgeSix (P.slice Q φ b)
  else 6 * P.chord Q j φ a b

noncomputable def Panel.sixFace (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (j : K G v x l c) (φ : α → Bits G v x l c) (t : Face V) :=
  P.sixEdge Q j φ t.1 t.2.1 + P.sixEdge Q j φ t.2.1 t.2.2 + P.sixEdge Q j φ t.2.2 t.1

theorem Panel.star_near (P : Panel G v x l f c)
    (out : P.outBC j) (ab : (cut G v).edge a b) (bd : (cut G v).edge b d)
    (da : (cut G v).edge d a) (hit : P.touches j (a,b,d)) :
    P.nearBit j a ∧ P.nearBit j b ∧ P.nearBit j d := by
  rcases hit with t|t|t
  · exact ⟨.inl t,P.adjacent_row out t ab,P.adjacent_row out t ((cut G v).symm da)⟩
  · exact ⟨P.adjacent_row out t ((cut G v).symm ab),.inl t,P.adjacent_row out t bd⟩
  exact ⟨P.adjacent_row out t da,P.adjacent_row out t ((cut G v).symm bd),.inl t⟩

theorem Panel.six_near (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (cutting : P.cutPair j ι κ) (ma : P.nearBit j a) (mb : P.nearBit j b) :
    P.sixEdge Q j ι a b = (P.slice Q ι a).edgeSix (P.slice Q ι b) := by
  unfold sixEdge
  split
  · rfl
  next miss =>
    obtain ⟨m,n⟩ := not_or.mp miss
    obtain ⟨_,_,_,row,_⟩ := cutting.2
    have s : (P.slice Q ι a).now.ad := by
      change (P.part ι a).ad
      rw [P.row_off row m]
      exact (ma.resolve_left m).1
    have t : (P.slice Q ι b).now.ad := by
      change (P.part ι b).ad
      rw [P.row_off row n]
      exact (mb.resolve_left n).1
    rw [P.chord_near Q cutting ma mb,ViewPair.edgeSix,ite_eq_left (And.intro s t)]

theorem Panel.six_outside (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (bad : ¬ DoubleUse G v) (go : P.bothSteps Q ι κ id) (cutting : P.cutPair j ι κ)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a)
    (no : ¬ P.touches j (a,b,d)) : P.sixFace Q j ι (a,b,d) = 0 := by
  simp only [touches,not_or] at no
  have t := P.spin_far Q bad go cutting ab bd da no.1 no.2.1 no.2.2
  unfold spin at t
  simp [sixFace,sixEdge,no.1,no.2.1,no.2.2]
  omega

theorem Panel.six_law (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (bad : ¬ DoubleUse G v) (go : P.bothSteps Q ι κ id) (cutting : P.cutPair j ι κ)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    (P.slice Q ι a).sixLaw (P.slice Q ι b) (P.slice Q ι d)
      (P.sixFace Q j ι (a,b,d)) := by
  by_cases hit : P.touches j (a,b,d)
  · obtain ⟨ma,mb,md⟩ := P.star_near cutting.1 ab bd da hit
    obtain ⟨ga,_,ra⟩ := P.near_shape Q cutting ma
    obtain ⟨gb,_,rb⟩ := P.near_shape Q cutting mb
    obtain ⟨gd,_,rd⟩ := P.near_shape Q cutting md
    obtain ⟨left,right⟩ := P.slice_route Q ι ab bd da
    obtain ⟨_,_,_,_,h⟩ := cutting.2
    obtain ⟨fwd,rev⟩ := P.slice_travel (Q := Q) bad go (P.row_root cutting.1 h) ab bd da
    rw [← ra,← rb,← rd] at rev
    have t : (P.slice Q ι a).patch (P.slice Q ι b) (P.slice Q ι d) :=
      ⟨ga,gb,gd,left,right,fwd,rev⟩
    change ViewPair.sixLaw _ _ _ (P.sixEdge Q j ι a b +
      P.sixEdge Q j ι b d + P.sixEdge Q j ι d a)
    rw [P.six_near Q cutting ma mb,P.six_near Q cutting mb md,P.six_near Q cutting md ma]
    exact ViewPair.six_law t
  rw [P.six_outside Q bad go cutting ab bd da hit]
  exact ViewPair.six_zero _ _ _

end Xinghan.Joint
