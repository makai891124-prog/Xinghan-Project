import ThirteenNeighborClash

/-! 连续两次起读至少一次有四种分组。第一份观察可以任意指定。 -/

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

open Xinghan.Joint.Views
open Xinghan.Fixed (jump)

theorem one_in_two (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts) (k : TriangleSpan (cut G v).edge) :
    four p ∨ four (next_panel p bad) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨x,y⟩ := not_or.mp no
  obtain ⟨δ,η,a⟩ := narrow p bad m k x
  obtain ⟨θ,ι,b⟩ := narrow _ bad (roll_table m) k y
  exact (show two p bad δ η θ ι from ⟨a,b⟩).impossible m

theorem double_window (h : scene G s v Y ts) (bad : ¬DoubleUse G v) (o : Seat) :
    open_at G s v Y o ∨ open_at G s v Y (jump o) := by
  obtain ⟨α,p⟩ := (h.views o).first
  rcases one_in_two p bad (h.views o).table.1 h.span with k|k
  · exact .inl (rich_of k)
  have t := rich_of k
  rw [roll_pos] at t
  exact .inr t

theorem visible_twice (h : scene G s v Y ts) (bad : ¬DoubleUse G v) (o : Seat) :
    readable G s v Y ts o ∨ readable G s v Y ts (jump o) :=
  (double_window h bad o).imp (real_view h) (real_view h)

end Xinghan.Joint.Neighbor
