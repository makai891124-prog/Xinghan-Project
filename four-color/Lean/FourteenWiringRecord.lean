import FourteenWiringRead

/-! 合法着色自动决定每个空位，并且决定每一对相邻三角形如何连线。 -/

namespace Xinghan.Joint.Wiring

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
variable {p q : Slot V → L} {i₁ i₂ i₃ i₄ : Slot V}

noncomputable def missing (a b c : Color) := Classical.choose (Xinghan.Kempe.three_miss a b c)

theorem omits (a b c : Color) :
    missing a b c ≠ a ∧ missing a b c ≠ b ∧ missing a b c ≠ c :=
  Classical.choose_spec (Xinghan.Kempe.three_miss a b c)

variable {α β γ δ : Color}

theorem single (a : α ≠ β) (b : β ≠ γ) (c : γ ≠ α)
    (u : δ ≠ α) (r : δ ≠ β) (t : δ ≠ γ) :
    δ = missing α β γ := by
  have d : Xinghan.Kempe.Distinct id α β γ (missing α β γ) :=
    ⟨a,c.symm,(omits _ _ _).1.symm,b,(omits _ _ _).2.1.symm,(omits _ _ _).2.2.symm⟩
  exact (((d.covers δ).resolve_left u).resolve_left r).resolve_left t

noncomputable def record (g : V → Color) : Slot V → Color
  | .inl x => g x
  | .inr (x,y,z) => missing (g x) (g y) (g z)

theorem empty (h : Proper G.edge g) (t : tri G x y z) (e : δ ≠ g x)
    (f : δ ≠ g y) (k : δ ≠ g z) : δ = record g (gap x y z) :=
  single (h _ _ t.1) (h _ _ t.2.1) (h _ _ t.2.2) e f k

theorem emitted (h : realizes G R g) : field G R (record g) := by
  intro a b j
  induction j with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | swap t =>
    exact empty h.1 t.swap (omits _ _ _).2.1 (omits _ _ _).1 (omits _ _ _).2.2
  | roll t =>
    exact empty h.1 t.roll (omits _ _ _).2.1 (omits _ _ _).2.2 (omits _ _ _).1
  | direct t f k => exact Classical.byContradiction (fun b => k ((h.2 _ _ _ _ t f).mpr b))
  | equal t f k =>
    have u := Classical.byContradiction (fun b => k ((h.2 _ _ _ _ t f).mpr b))
    simp only [gap,record,u]
  | cross t f k =>
    exact empty h.1 f (h.1 _ _ t.2.2) (h.1 _ _ t.2.1).symm ((h.2 _ _ _ _ t f).mp k)
  | back t f k =>
    exact (empty h.1 t (h.1 _ _ f.2.2) (h.1 _ _ f.2.1).symm ((h.2 _ _ _ _ t f).mp k).symm).symm

end Xinghan.Joint.Wiring
