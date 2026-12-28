import ThirteenFourSeatsSeats

/-! 一般四色目标归约到连续四席。每席至少四种可在表内区分的分组，且没有一块占到一半。 -/

namespace Xinghan.Joint.FourSeats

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
open Xinghan.Joint.Fourteen (gap off)
variable {X : Nat → V → Color}

open Xinghan.Joint.WindowTen (same run exchange first_ten)

open Xinghan.Joint.Offset (Tape)

open Xinghan.Joint.RootClock (tape at_n root_ink mark stable)
open Xinghan.Joint.Overlaps (returned along)
variable {Z' : Nat → V → Color}

open Xinghan.Joint.Stitched (witness aligned force changed alike line_up)
variable {D₀ D₁ D₂ : List (V → Color)}

open Xinghan.Joint.MassClock (recurrent growth at_frame)
open Xinghan.Joint.Translate (advance gap_five)
variable {r : Bool}

open Xinghan.Joint.GateClock (locked below_half below separated half_locked)
open Xinghan.Joint.Views (readable real_view rich_of)
open Xinghan.Shadow (next)

theorem four_seats (h : scene G s v Y ts) (bad : ¬DoubleUse G v) :
    ∃ o, run_four G s v Y ts o := by
  by_cases k : ∃ o, locked G v (pos Y o) (s.erase v)
  · obtain ⟨o,e⟩ := k
    exact ⟨o,remaining h bad o e⟩
  have c (o : Seat) := at_seat h bad o (fun e => k ⟨o,e⟩)
  exact ⟨.p,c _,c _,c _,c _⟩

def wide (G : Graph V) (s : List V) (v : V) (Y : Seat → V) (ts : List (Face V)) :=
  scene G s v Y ts ∧ ∃ o, run_four G s v Y ts o

def wide_exit := ∀ (V : Type) (G : Graph V) (s : List V) (v : V)
  (Y : Seat → V) (ts : List (Face V)), wide G s v Y ts → DoubleUse G v

theorem four_iff_wide : FourColor ↔ wide_exit := by
  rw [Completion.four_iff_exit]
  constructor
  · exact fun e V G s v Y ts h => e V G s v Y ts h.1
  intro r V G s v Y ts h
  apply Classical.byContradiction
  intro bad
  exact bad (r V G s v Y ts ⟨h,four_seats h bad⟩)

end Xinghan.Joint.FourSeats
