import FourteenGapFanResult

/-! 把空位值设为三点和的相反数。相邻两页的平方和之差立即分出两种接法。 -/

namespace Xinghan.Joint.Moments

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
variable {α β γ δ ι κ : Int} {u₁ u₂ u₃ : V → Int}

def gapValue (α β γ : Int) := -(α + β + γ)

def score (α β γ : Int) :=
  α * α + β * β + γ * γ + gapValue α β γ * gapValue α β γ

def equal_score (G : Graph V) (u : V → Int) (k : Int) :=
  ∀ a b c, tri G a b c → score (u a) (u b) (u c) = k

def extend (u : V → Int) : Slot V → Int
  | .inl x => u x
  | .inr (x,y,z) => gapValue (u x) (u y) (u z)

def switches (u : V → Int) := fun x y => u x ≠ u y

theorem edge_form (α β γ : Int) :
    score α β γ = (α + β) * (α + β) + (β + γ) * (β + γ) + (γ + α) * (γ + α) := by
  unfold score gapValue
  grind only

theorem factor (α β γ δ : Int) :
    score α β γ - score α β δ = 2 * (γ - δ) * (α + β + γ + δ) := by
  unfold score gapValue
  grind only

theorem same : score α β γ = score α β δ ↔ γ = δ ∨ γ = gapValue α β δ := by
  rw [← Int.sub_eq_zero,factor,Int.mul_eq_zero,Int.mul_eq_zero]
  unfold gapValue
  omega

theorem at_cross (h : equal_score G u₁ k) (t : tri G x y z) (n : tri G x y w)
    (e : u₁ z ≠ u₁ w) : u₁ z = gapValue (u₁ x) (u₁ y) (u₁ w) :=
  (same.mp ((h _ _ _ t).trans (h _ _ _ n).symm)).resolve_left e

theorem wired (h : equal_score G u₁ k) : field G (switches u₁) (extend u₁) := by
  intro a b t
  induction t with
  | refl => rfl
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | swap | roll => simp only [extend,gap, gapValue]; omega
  | direct _ _ e => exact Classical.byContradiction e
  | equal _ _ e =>
    simp only [switches,ne_eq,not_not] at e
    simp only [extend,gap,e]
  | cross t n e => exact at_cross h t n e
  | back t n e => exact (at_cross h n t (Ne.symm e)).symm

theorem four_terms (m : net G) (h : equal_score G u₁ k) (t : tri G x y z)
    (n : tri G a b c) : (page (extend u₁) x y z).Perm (page (extend u₁) a b c) :=
  same_page m (wired h) t n

end Xinghan.Joint.Moments
