import ThirteenGateClockClash

/-! 五个起读位置至多一个能出现占一半的分组。无须假设只有三种分组。 -/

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

theorem separated (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts) (k : locked G v Y l)
    (a : 0 < n) (b : n < 5) : ¬locked G v (Flights.spin Y n) l := by
  intro h
  have d : n = 1 ∨ n = 4 ∨ n = 2 ∨ n = 3 := by omega
  rcases d with rfl|rfl|rfl|rfl
  · exact neighbor p bad m k h (.inl rfl)
  · exact neighbor p bad m k h (.inr rfl)
  · apply three (at_time p bad 2) bad (along m 2) h
    rw [← spin_plus,show 2+3 = 5 from rfl,spin_cycle]
    exact k
  exact three p bad m k h

def below_half (G : Graph V) (v : V) (Y : Seat → V) (l : List V) :=
  ∀ α, ∀ p : Panel G v Y l tones α, ∀ S, Full (cut G v).edge (lanePin Y l) α S →
    2 * p.space.length < S.length

theorem below (m : Surface (cut G v).edge Y ts) (bad : ¬DoubleUse G v)
    (a : ¬locked G v Y l) : below_half G v Y l := by
  intro α p S u
  exact Nat.lt_of_not_le fun b => a (half_locked p bad m u b)

theorem single_half (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts) (full : Full (cut G v).edge (lanePin Y l) α D₀)
    (big : D₀.length ≤ 2 * p.space.length)
    (a : 0 < n) (b : n < 5) : below_half G v (Flights.spin Y n) l :=
  below (along m n) bad (separated p bad m (half_locked p bad m full big) a b)

end Xinghan.Joint.GateClock
