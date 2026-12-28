import ThirteenTranslateResult
import ThirteenStitchCurl

/-! 两份逐步读数在一个时刻共用分组。紧邻这次读数的根路径也重合。 -/

namespace Xinghan.Joint.Stitched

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

def alike (X Z' : Nat → V → Color) (l : List V) (n : Nat) :=
  ∀ i ∈ l, mask (X (n+1)) i = mask (Z' (n+1)) i

def hold (X Z' : Nat → V → Color) (l : List V) (n : Nat) :=
  ∀ i ∈ l, (mark (X n i) (X (n+1) i) ↔ mark (Z' n i) (Z' (n+1) i)) ∧
     (mark (X n i) (X (n+1) i) → X (n+1) i = Z' (n+1) i)

theorem preserve (p : Panel G v Y l tones α) (q : Panel G v Y l tones β)
    (bad : ¬DoubleUse G v) (n : Nat)
    (h : alike (fly G v l Y α) (fly G v l Y β) l n) :
    hold (fly G v l Y α) (fly G v l Y β) l n := by
  intro i m
  exact RootClock.inherited (at_time p bad n) (at_time q bad n) h m

structure aligned (X : Nat → V → Color) (l : List V) : Prop where
  one : same X l 1 11
  four : same X l 4 14
  left : hold X (fun t => X (10+t)) l 0
  right : stable X l

theorem line_up (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (e : returned (fly G v l Y α) l 1) (f : returned (fly G v l Y α) l 4) :
    aligned (fly G v l Y α) l := by
  have q := at_time p bad 10
  rw [RootClock.after_ten Y 0] at q
  have w : fly G v l Y α 11 = hop G v l Y (fly G v l Y α 10) := by
    rw [show 11 = (0+10)+1 from rfl,fly,RootClock.after_ten]
    rfl
  refine ⟨e,f,?_,?_⟩
  · intro i m
    have r : RootClock.agree G v l Y α (fly G v l Y α 10) := by
      intro i h
      rw [← w]
      exact e i h
    have t := RootClock.inherited p q r m
    rw [← w] at t
    exact t
  have h := RootClock.roots p bad 0 f
  simpa only [Nat.zero_add] using h

end Xinghan.Joint.Stitched
