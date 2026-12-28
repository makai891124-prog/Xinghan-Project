import ThirteenStitchedCharged

/-! 将非零面的指定角转到首位。三个物理顶点固定，指定角的两次回返都是从 B 到 C。 -/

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

def window (X : Nat → V → Color) (x y z : V) := Stitch.site (tape X x) (tape X y) (tape X z)
def changed (X : Nat → V → Color) (x : V) :=
  X 1 x = tones .B ∧ X 4 x = tones .B ∧ X 11 x = tones .C ∧ X 14 x = tones .C

theorem recorded (f : film G l Y X) (m : x ∈ l)
    (s : Stitch.scene (tape X x) (tape X y) (tape X z)) (h : Stitch.skip (tape X x)) :
    window X x y z ∧ changed X x :=
  ⟨⟨s,.inr h.1,.inr h.2.1⟩,(RootClock.b_bit f m 1 (by omega)).mp h.1,
    (RootClock.b_bit f m 4 (by omega)).mp h.2.1,
    (RootClock.c_bit f m 11 (by omega)).mp h.2.2.1,
    (RootClock.c_bit f m 14 (by omega)).mp h.2.2.2⟩

theorem contact (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts) (a : aligned (fly G v l Y α) l) :
    ∃ x y z, occurs ts x y z ∧ window (fly G v l Y α) x y z ∧ changed (fly G v l Y α) x := by
  let X := fly G v l Y α
  obtain ⟨⟨x,y,z⟩,h,c⟩ := charged p bad m
  have t : tri (cut G v) x y z := m.1 _ h
  have f := make_film p bad
  have no : ¬Stitch.safe (tape X x) (tape X y) (tape X z) :=
    fun u => c (Stitch.curl (actual f a t) u)
  have k : Stitch.scene (tape X x) (tape X y) (tape X z) :=
    Classical.byContradiction fun e => no fun s => (e s).elim
  by_cases r : Stitch.skip (tape X x)
  · exact ⟨x,y,z,.inl h,recorded f (f.table.2 _ _ t.1).1 k r⟩
  by_cases q : Stitch.skip (tape X y)
  · exact ⟨y,z,x,.inr (.inr h),recorded f (f.table.2 _ _ t.2.1).1 k.turn q⟩
  have v : Stitch.skip (tape X z) := Classical.byContradiction fun e => no fun _ => ⟨r,q,e⟩
  exact ⟨z,x,y,.inr (.inl h),recorded f (f.table.2 _ _ t.2.2).1 k.turn.turn v⟩

end Xinghan.Joint.Stitched
