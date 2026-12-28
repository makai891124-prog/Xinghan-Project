import ThirteenFourSeatsTrio

/-! 把换色次序还原为五圈上的物理位置。每一处都允许独立选参考背景。 -/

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

def light (G : Graph V) (s : List V) (v : V) (Y : Seat → V) (ts : List (Face V)) (o : Seat) :=
  readable G s v Y ts o ∧ below_half G v (pos Y o) (s.erase v) ∧
    ¬locked G v (pos Y o) (s.erase v)

theorem at_seat (h : scene G s v Y ts) (bad : ¬DoubleUse G v) (o : Seat)
    (k : ¬locked G v (pos Y o) (s.erase v)) : light G s v Y ts o := by
  obtain ⟨α,p⟩ := (h.views o).first
  have m := (h.views o).table.1
  exact ⟨real_view h (rich_of (fourth p bad m k)),below m bad k,k⟩

theorem offsets (Y : Seat → V) (o : Seat) :
    Flights.spin (pos Y o) 2 = pos Y (next o) ∧
    Flights.spin (pos Y o) 4 = pos Y (next (next o)) ∧
    Flights.spin (pos Y o) 1 = pos Y (next (next (next o))) ∧
    Flights.spin (pos Y o) 3 = pos Y (next (next (next (next o)))) := by
  constructor
  · funext i; cases o <;> cases i <;> rfl
  constructor
  · funext i; cases o <;> cases i <;> rfl
  constructor <;> funext i <;> cases o <;> cases i <;> rfl

def run_four (G : Graph V) (s : List V) (v : V) (Y : Seat → V) (ts : List (Face V)) (o : Seat) :=
  light G s v Y ts (next o) ∧ light G s v Y ts (next (next o)) ∧
  light G s v Y ts (next (next (next o))) ∧ light G s v Y ts (next (next (next (next o))))

theorem remaining (h : scene G s v Y ts) (bad : ¬DoubleUse G v) (o : Seat)
    (k : locked G v (pos Y o) (s.erase v)) : run_four G s v Y ts o := by
  obtain ⟨α,p⟩ := (h.views o).first
  have t {n : Nat} (a : 0 < n) (b : n < 5) := separated p bad (h.views o).table.1 k a b
  obtain ⟨a,b,c,d⟩ := offsets Y o
  refine ⟨at_seat h bad _ ?_,at_seat h bad _ ?_,at_seat h bad _ ?_,at_seat h bad _ ?_⟩
  · rw [← a]
    exact t (by omega) (by omega)
  · rw [← b]
    exact t (by omega) (by omega)
  · rw [← c]
    exact t (by omega) (by omega)
  rw [← d]
  exact t (by omega) (by omega)

end Xinghan.Joint.FourSeats
