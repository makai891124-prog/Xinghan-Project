import ThirteenNeighborWindow

/-! 在实际五圈上，未达四种的位置只能落在同一条边的两端。因此另有连续三个位置达到四种。 -/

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
open Xinghan.Shadow (next)

theorem three_seats {P : Seat → Prop} (h : ∀ i, P i ∨ P (jump i)) :
    ∃ i, P i ∧ P (next i) ∧ P (next (next i)) := by
  by_cases all : ∀ i, P i
  · exact ⟨.p,all _,all _,all _⟩
  obtain ⟨i,m⟩ := Classical.not_forall.mp all
  have a : P (next (next (next i))) := (h i).resolve_left m
  have b : P (next (next i)) := by
    have e := h (next (next i))
    have k : jump (next (next i)) = i := by cases i <;> rfl
    rw [k] at e
    exact e.resolve_right m
  rcases h (next i) with c|c
  · exact ⟨next i,c,b,a⟩
  exact ⟨next (next i),b,a,c⟩

theorem consecutive (h : scene G s v Y ts) (bad : ¬DoubleUse G v) :
    ∃ i, readable G s v Y ts i ∧ readable G s v Y ts (next i) ∧
      readable G s v Y ts (next (next i)) :=
  three_seats (visible_twice h bad)

def three_rich (G : Graph V) (s : List V) (v : V) (Y : Seat → V)
    (ts : List (Face V)) :=
  scene G s v Y ts ∧ ∃ i, readable G s v Y ts i ∧ readable G s v Y ts (next i) ∧
    readable G s v Y ts (next (next i))

def rich_exit := ∀ (V : Type) (G : Graph V) (s : List V) (v : V)
  (Y : Seat → V) (ts : List (Face V)), three_rich G s v Y ts → DoubleUse G v

theorem four_iff_rich : FourColor ↔ rich_exit := by
  rw [Completion.four_iff_exit]
  constructor
  · exact fun e V G s v Y ts h => e V G s v Y ts h.1
  intro r V G s v Y ts h
  apply Classical.byContradiction
  intro bad
  exact bad (r V G s v Y ts ⟨h,consecutive h bad⟩)

end Xinghan.Joint.Neighbor
