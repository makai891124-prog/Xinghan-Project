import ThirteenGateClockHalf

/-! 相隔一或四步的两个起读位置不能都由一点固定。 -/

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

theorem always_one (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (n : Nat) (k : locked G v (Flights.spin Y n) l) :
    returned (fly G v l Y α) l n ∨ returned (fly G v l Y α) l (n+5) := by
  obtain ⟨i,r,h⟩ := k
  by_cases e : mask (fly G v l Y α n) i = r
  · exact .inl ((advance _ _ _ _ _ n 0).mpr (h.gains (at_time p bad n) bad e))
  exact .inr ((advance _ _ _ _ _ n 5).mpr (h.later (at_time p bad n) bad e))

theorem neighbor (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts) (a : locked G v Y l)
    (b : locked G v (Flights.spin Y n) l) (d : n = 1 ∨ n = 4) : False := by
  have u := always_one p bad 0 a
  have v := always_one p bad 5 (by rw [spin_cycle]; exact a)
  have z := always_one p bad n b
  have k (x y : Nat) (l : x < y) (u : y ≤ x+5) := Translate.spacing p bad m l u
  rcases z with t|t
  · rcases u with f|f
    · have e := k _ _ (show 0 < n by omega) (by omega) f t
      omega
    have e := k _ _ (show n < 0+5 by omega) (by omega) t f
    omega
  rcases v with f|f
  · have e := k _ _ (show 5 < n+5 by omega) (by omega) f t
    omega
  have e := k _ _ (show n+5 < 5+5 by omega) (by omega) t f
  omega

end Xinghan.Joint.GateClock
