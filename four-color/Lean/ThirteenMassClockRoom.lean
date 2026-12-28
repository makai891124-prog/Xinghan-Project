import ThirteenMassClockRead

/-! 跨两份分组比较同一顶点的取色。两侧精选各至少半数，不能另留一行。 -/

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

variable {U : Type} {L₀ : List U} {f g : U → V → Color}

theorem no_room (p : Panel G v Y l tones α) (q : Panel G v Z l tones β)
    (nd : L₀.Nodup) (r : (L₀.map f).Perm p.space) (s : (L₀.map g).Perm q.space)
    (u : U) (m : u ∈ L₀)
    (a : γ ∈ p.space) (b : δ ∈ q.space) (ca : γ x = tones .C) (db : δ x = tones .B)
    (cb : f u x = tones .B) (da : g u x = tones .C)
    (h : ∀ i ∈ L₀, f i x = tones .C → g i x = tones .C) : False := by
  have e := large_read p r a x
  have t := large_read q s b x
  refine room nd _ _ e t ?_ u m ?_ ?_
  · intro i k hi hj
    have c := h i k ((of_decide_eq_true hi).trans ca)
    have d := (of_decide_eq_true hj).trans db
    exact (show tones .C ≠ tones .B from by intro k; contradiction) (c.symm.trans d)
  · intro k
    exact (show tones .B ≠ tones .C from by intro k; contradiction) (cb.symm.trans ((of_decide_eq_true k).trans ca))
  intro k
  exact (show tones .C ≠ tones .B from by intro k; contradiction) (da.symm.trans ((of_decide_eq_true k).trans db))

noncomputable def at_frame (G : Graph V) (v : V) (l : List V) (Y : Seat → V) (n : Nat)
    (β : V → Color) := fly G v l Y β n

theorem in_block (p : Panel G v Y l tones α) (r : β ∈ p.space) (s : γ ∈ p.space) :
    mask β = mask γ :=
  (p.space_spec.mp r).2.trans (p.space_spec.mp s).2.symm

end Xinghan.Joint.MassClock
