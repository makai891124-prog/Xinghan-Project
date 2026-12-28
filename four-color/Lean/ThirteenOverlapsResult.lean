import ThirteenOverlapsTwo

/-! 在任意真实受阻轨道上，三次连续起读至多一次十步分组复原。 -/

namespace Xinghan.Joint.Overlaps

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

theorem along (m : Surface G.edge Y ts) (n : Nat) : Surface G.edge (Flights.spin Y n) ts := by
  induction n with
  | zero => exact m
  | succ n ih => exact roll_table ih

def returned (X : Nat → V → Color) (l : List V) (t : Nat) := same X l t (t+10)

theorem gap_two (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts) (n : Nat)
    (k : returned (fly G v l Y α) l n) :
    ¬ returned (fly G v l Y α) l (n+1) ∧ ¬ returned (fly G v l Y α) l (n+2) := by
  let F := fly G v l Y α
  have f := slice p bad n
  have e : same (fun t => F (n+t)) l 0 10 := k
  constructor
  · intro h
    apply one_step f (surface_rim (along m n)) e
    change same F l (n+1) (n+11)
    exact h
  intro h
  apply two_steps f (surface_rim (along (along m n) 2)) e
  change same F l (n+2) (n+12)
  exact h

theorem at_most_one (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts) (n : Nat) :
    let R := returned (fly G v l Y α) l
    Fourteen.gap (R n) (R (n+1)) (R (n+2)) :=
  ⟨fun e => (gap_two p bad m n e.1).1 e.2,fun e => (gap_two p bad m n e.1).2 e.2,
    fun e => (gap_two p bad m (n+1) e.1).1 e.2⟩

end Xinghan.Joint.Overlaps
