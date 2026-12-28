import ThirteenTranslateBounce

/-! 六个连续起点中至多两个回返。如果有两个，一定相距三步。 -/

namespace Xinghan.Joint.Translate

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
open Xinghan.Joint.Fourteen (Signal Tail Line Read gap off weight)
variable {X : Nat → V → Color}

open Xinghan.Joint.WindowTen (same run exchange first_ten)

open Xinghan.Fixed (Block move paletteAt turn run5 back5)
open Xinghan.Joint.Overlaps (returned along)
variable {ξ : Color → Color} {ρ : Ink → Color}

theorem advance (G : Graph V) (v : V) (l : List V) (Y : Seat → V) (α : V → Color)
    (n k : Nat) : returned (fly G v l Y α) l (n+k) ↔
      returned (fly G v l (Flights.spin Y n) (fly G v l Y α n)) l k := by
  unfold returned same
  simp only [Nat.add_assoc,fly_plus G v l Y α n]

theorem gap_five (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts) (n : Nat)
    (k : returned (fly G v l Y α) l n) :
    ¬ returned (fly G v l Y α) l (n+5) := by
  intro h
  exact five_base (at_time p bad n) bad (along m n) ((advance _ _ _ _ _ n 0).mp k)
    ((advance _ _ _ _ _ n 5).mp h)

theorem spacing (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts) {n j : Nat} (lo : n < j) (hi : j ≤ n+5)
    (k : returned (fly G v l Y α) l n) (h : returned (fly G v l Y α) l j) :
    j = n+3 := by
  have ⟨r,s⟩ := Overlaps.gap_two p bad m n k
  have t := RootClock.gap_four p bad m n k
  have u := gap_five p bad m n k
  have a : j ≠ n+1 := fun e => r (e ▸ h)
  have b : j ≠ n+2 := fun e => s (e ▸ h)
  have c : j ≠ n+4 := fun e => t (e ▸ h)
  have d : j ≠ n+5 := fun e => u (e ▸ h)
  omega

end Xinghan.Joint.Translate
