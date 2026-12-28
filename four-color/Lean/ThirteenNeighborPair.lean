import ThirteenFlightsLap

/-! 第一处大块给出两份实现。它们在下一处都是独占分组的行，因此其余实现全部进入下一处给出的两份实现。 -/

namespace Xinghan.Joint.Neighbor

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Completion (tones separate scene)
open Xinghan.Kempe (Color Walk Link Two)
open Xinghan.Shadow (Ink Seat Chart)
open Xinghan.Fixed (pos lanePin Good Wheel)
open Xinghan.BitFiber
open Xinghan.Flux (Surface)
variable {Y Z : Seat → V} {α β γ δ η θ ι : V → Color} {ts : List (Face V)} {o : Seat}
open Xinghan.Joint.Relay
open Xinghan.Joint.Completion (real_difference differ)
variable {p : Panel G v Y l tones α} {q : Panel G v Y l tones β}
variable {bad : ¬DoubleUse G v}

open Xinghan.Joint.Views (copy_inside copy_keeps)
open Xinghan.Joint.Windows (film role stillD stillMask incompatible)
variable {n : Nat}

open Xinghan.Joint.Flights
variable {u₁ : (cut G v).edge (Y .p) i} {u₂ : (cut G v).edge (Y .q) i}

structure two (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (δ η θ ι : V → Color) : Prop where
  left : relay p bad δ η
  right : relay (next_panel p bad) bad θ ι

theorem two.to_right (t : two p bad δ η θ ι) (m : p.legal β) (a : β ≠ δ) (b : β ≠ η) :
    step G v Y β = θ ∨ step G v Y β = ι :=
  t.right.rest _ _ t.left.forward _ (next_legal p bad m)
    (fun e => a (step_inj _ _ _ e)) (fun e => b (step_inj _ _ _ e))

theorem two.to_D (t : two p bad δ η θ ι) (m : p.legal β)
    (e : mask β i ≠ mask δ i) (a : u ∈ l) :
    hop G v l Y β u = tones .D ↔ θ u = tones .D := by
  have b : β ≠ δ := fun h => e (congrArg (fun r => mask r i) h)
  have c : β ≠ η := by
    rintro rfl
    exact e (congrFun t.left.together.symm i)
  rw [inside _ _ _ _ a]
  rcases t.to_right m b c with w|w
  · rw [w]
  rw [w]
  exact Iff.of_eq (congrFun t.right.sameD.symm u)

theorem two.at_most (t : two p bad δ η θ ι) (m : p.legal β) (k : p.legal γ)
    (e : mask β i ≠ mask δ i) (f : mask γ i ≠ mask δ i) (n : β ≠ γ)
    {ξ : V → Color} (w : p.legal ξ) (b : ξ ≠ δ) (c : ξ ≠ η) : ξ = β ∨ ξ = γ := by
  have one := t.to_right m (by grind only)
    (fun h => e (by rw [h,t.left.together]))
  have two := t.to_right k (by grind only)
    (fun h => f (by rw [h,t.left.together]))
  have three := t.to_right w b c
  have ne : step G v Y β ≠ step G v Y γ := fun h => n (step_inj _ _ _ h)
  have h : step G v Y ξ = step G v Y β ∨ step G v Y ξ = step G v Y γ := by grind only
  exact h.imp (fun a => step_inj _ _ _ a) (fun a => step_inj _ _ _ a)

end Xinghan.Joint.Neighbor
