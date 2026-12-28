import ThirteenNeighborPair

/-! 大块中两行五步后都进入另一侧。它们不同，恰好用尽所有余位。因此任一行在指定点回到原位时，其整张分组必与大块相同。 -/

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

theorem two.left_mask (t : two p bad δ η θ ι) (u : (cut G v).edge (Y .p) i)
    (v' : (cut G v).edge (Y .q) i) (m : p.legal β)
    (e : mask β i = mask δ i) : mask β = mask δ := by
  by_cases a : β = δ
  · rw [a]
  by_cases b : β = η
  · rw [b,t.left.together]
  have c := t.left.ok
  have d := t.left.fine
  have n : lap G v l Y δ ≠ lap G v l Y η := fun h => t.left.ne (lap_inj p bad c d h)
  have x : mask (lap G v l Y δ) i ≠ mask δ i := by
    rw [lap_bit p bad u v' c]
    simp
  have y : mask (lap G v l Y η) i ≠ mask δ i := by
    rw [lap_bit p bad u v' d,t.left.together]
    simp
  rcases t.at_most (lap_legal p bad c) (lap_legal p bad d) x y n m a b with k|k
  · exact (x (k ▸ e)).elim
  exact (y (k ▸ e)).elim

theorem two.again (t : two p bad δ η θ ι) (u : (cut G v).edge (Y .p) i)
    (w : (cut G v).edge (Y .q) i) (m : p.legal β)
    (e : mask β i ≠ mask δ i) : mask (lap G v l Y β) = mask δ := by
  apply t.left_mask u w (lap_legal p bad m)
  rw [lap_bit p bad u w m]
  cases a : mask β i <;> cases b : mask δ i <;> simp [a,b] at *

end Xinghan.Joint.Neighbor
