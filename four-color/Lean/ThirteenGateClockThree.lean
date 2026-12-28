import ThirteenGateClockNeighbor

/-! 两处读数相隔三步时，起点命中会迫使第三步命中。反向从第三步出发，第七步也必须命中原位置。 -/

namespace Xinghan.Joint.GateClock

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

variable {b₀ : Bool}

theorem gate.ten (h : gate G v Y l i r) (p : Panel G v Y l tones α)
    (bad : ¬DoubleUse G v) (t : mask α i = r) :
    mask (fly G v l Y α 10) i = r :=
  (h.gains p bad t i (p.finite.2 _ _ h.left).2).symm.trans t

theorem gate.third (h : gate G v Y l i r) (k : gate G v (Flights.spin Y 3) l j b₀)
    (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts) (t : mask α i = r) :
    mask (fly G v l Y α 3) j = b₀ := by
  apply Classical.byContradiction
  intro no
  have a := (advance _ _ _ _ _ 3 5).mpr (k.later (at_time p bad 3) bad no)
  have u : gate G v (Flights.spin Y 10) l i r := by
    rw [RootClock.after_ten Y 0]
    exact h
  have b := (advance _ _ _ _ _ 10 0).mpr (u.gains (at_time p bad 10) bad (h.ten p bad t))
  exact (Overlaps.gap_two p bad m 8 a).2 b

theorem gate.back (h : gate G v Y l i r) (k : gate G v (Flights.spin Y 3) l j b₀)
    (q : Panel G v (Flights.spin Y 3) l tones β) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts) (t : mask β j = b₀) :
    mask (fly G v l (Flights.spin Y 3) β 7) i = r := by
  let Z := Flights.spin Y 3
  have a := k.gains q bad t
  have u : gate G v (Flights.spin Z 2) l i r := by
    rw [show Flights.spin Z 2 = Y from (spin_plus Y 3 2).symm.trans (spin_cycle Y)]
    exact h
  have b : mask (fly G v l Z β 2) i ≠ r := by
    intro yes
    have e := (advance _ _ _ _ _ 2 0).mpr (u.gains (at_time q bad 2) bad yes)
    exact (Overlaps.gap_two q bad (along m 3) 0 a).2 e
  change mask (fly G v l Z β (2+5)) i = r
  rw [fly_plus]
  exact u.after (at_time q bad 2) bad b

end Xinghan.Joint.GateClock
