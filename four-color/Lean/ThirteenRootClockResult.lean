import ThirteenRootClockPath

/-! 在真实受阻轨道上，错开四步时只需两次分组复原，根区及其逐点颜色由实际双色路给出。 -/

namespace Xinghan.Joint.RootClock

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

open Xinghan.Joint.Overlaps (returned along)

theorem plus_five (Y : Seat → V) (n : Nat) : Flights.spin Y (n+5) = Flights.spin Y n := by
  rw [spin_plus,spin_cycle]

theorem after_ten (Y : Seat → V) (n : Nat) :
    Flights.spin Y (n+10) = Flights.spin Y n := by
  exact (plus_five Y (n+5)).trans (plus_five Y n)

theorem roots (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v) (n : Nat)
    (k : returned (fly G v l Y α) l (n+4)) :
    stable (fun i => fly G v l Y α (n+i)) l := by
  let F := fly G v l Y α
  have r := at_time p bad (n+3)
  have q : Panel G v (Flights.spin Y (n+3)) l tones (F (n+13)) := by
    have z := at_time p bad ((n+3)+10)
    rw [after_ten] at z
    exact z
  have w : F (n+14) = hop G v l (Flights.spin Y (n+3)) (F (n+13)) := by
    change fly G v l Y α (((n+3)+10)+1) = _
    rw [fly,after_ten]
  have a : agree G v l (Flights.spin Y (n+3)) (F (n+3)) (F (n+13)) := by
    intro i m
    rw [← w]
    exact k i m
  intro i m
  have e := inherited r q a m
  rw [← w] at e
  exact e

theorem gap_four (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts) (n : Nat)
    (k : returned (fly G v l Y α) l n) :
    ¬ returned (fly G v l Y α) l (n+4) := by
  intro h
  exact closed (slice p bad n) k h (roots p bad n h) (surface_rim (along m n))

end Xinghan.Joint.RootClock
