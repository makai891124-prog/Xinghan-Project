import FourteenVacancyTag

/-! 由一整张面表恢复相容场。无须事先给报告规定四个可取值。 -/

namespace Xinghan.Joint.Vacancy

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Joint.Chambers (tri spread net)
variable {L M : Type} {R S : V → V → Prop} {g : V → Color}
open Xinghan.Joint.Wiring
variable {p q : Slot V → L} {i₁ i₂ i₃ i₄ : Slot V}
open Xinghan.Joint.Reading (faithful avoids)
variable {F : V → V → V → L} {α β : L}

theorem compatible (p : plain G F) (h : consistent G F) :
    field G (changed G F) (read G F) := by
  intro a b k
  induction k with
  | refl => rfl
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | swap t => exact congrArg Sum.inl (p _ _ _ t).1
  | roll t => exact congrArg Sum.inl (p _ _ _ t).2
  | direct _ _ k => exact Classical.byContradiction k
  | equal t n k =>
    exact congrArg Sum.inl (Classical.byContradiction (fun e => k ((switch h t n).mpr e)))
  | cross t n k => exact (prescribed h).mpr (request t n ((switch h t n).mp k))
  | back t n k => exact ((prescribed h).mpr (request n t ((switch h t n).mp k).symm)).symm

theorem avoids (p : plain G F) (h : consistent G F) (j : avoids_own G F) :
    Reading.avoids G (read G F) := by
  intro x y z t
  have k : ∀ i u w, tri G i u w → tag G F i ≠ Sum.inl (F i u w) :=
    fun _ _ _ n b => j _ _ _ n ((prescribed h).mp b)
  have r := k _ _ _ t.roll
  have u := k _ _ _ t.roll.roll
  rw [← (p _ _ _ t).2] at r
  rw [← (p _ _ _ t.roll).2,← (p _ _ _ t).2] at u
  exact ⟨k _ _ _ t,r,u⟩

theorem forced (m : net G) (p : plain G F) (h : consistent G F) (j : avoids_own G F)
    (t : tri G x y z) (e : tag G F x = tag G F y) : free G F x := by
  rintro ⟨i,r⟩
  obtain ⟨a,b,c,n,u⟩ := source r
  apply Reading.unique m (compatible p h) (avoids p h j) t e
  exact ⟨a,b,c,n,(congrArg Sum.inl u).trans ((prescribed h).mpr r).symm⟩

theorem different (m : net G) (p : plain G F) (h : consistent G F) (j : avoids_own G F)
    (t : tri G x y z) (u : untied G F x y) : tag G F x ≠ tag G F y := by
  intro e
  have k := forced m p h j t e
  have r := forced m p h j t.swap e.symm
  rw [blank k,blank r] at e
  apply u k
  rw [Sum.inr.inj e]
  exact .refl _

end Xinghan.Joint.Vacancy
