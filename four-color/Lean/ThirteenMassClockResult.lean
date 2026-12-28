import ThirteenMassClockShift

/-! 十步后仍在同一分组的所有行若第三步也落在一个分组，后者必须更大。 -/

namespace Xinghan.Joint.MassClock

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Completion (tones separate)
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

def recurrent (p : Panel G v Y l tones α) :=
  ∀ δ ∈ p.space, fly G v l Y δ 10 ∈ p.space

theorem growth (p : Panel G v Y l tones α) (q : Panel G v Z l tones β)
    (bad : ¬DoubleUse G v) (m : Surface (cut G v).edge Y ts)
    (a : recurrent p) (b : ∀ δ ∈ p.space, fly G v l Y δ 3 ∈ q.space) :
    p.space.length < q.space.length := by
  apply Nat.lt_of_not_le
  intro no
  have h (δ) (u : δ ∈ p.space) : fly G v l Y δ 13 ∈ q.space := by
    rw [show 13 = 10+3 from rfl,fly_plus,RootClock.after_ten Y 0]
    exact b _ (a _ u)
  have k (δ) (u : δ ∈ p.space) : fly G v l Y δ 20 ∈ p.space := by
    rw [show 20 = 10+10 from rfl,fly_plus,RootClock.after_ten Y 0]
    exact a _ (a _ u)
  apply batch bad (along m 9) p q (different p bad 9) (fun _ => slide p bad)
  · intro γ v
    obtain ⟨δ,r,rfl⟩ := List.mem_map.mp v
    rw [at_frame,← fly_plus]
    exact a _ r
  · rw [shifted]
    exact lands p q bad h no
  · rw [shifted]
    exact lands p p bad k (Nat.le_refl _)
  intro γ v
  obtain ⟨δ,r,rfl⟩ := List.mem_map.mp v
  rw [at_frame,← fly_plus,show 9+14 = 10+13 from rfl,fly_plus,RootClock.after_ten Y 0]
  exact h _ (a _ r)

end Xinghan.Joint.MassClock
