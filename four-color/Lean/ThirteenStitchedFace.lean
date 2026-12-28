import ThirteenStitchedAlign

/-! 将任意实边、三角形及两组回返装入同一份记录。 -/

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

theorem point (f : film G l Y X) (a : aligned X l) (m : i ∈ l) :
    Stitch.regular (tape X i) := by
  have d (t : Nat) (k : t ≤ 14) := (at_n f m t k).1
  have r (t : Nat) (k : t ≤ 14) := (at_n f m t k).2.2
  have u : mark (X 0 i) (X 1 i) → (X 1 i = tones .D ↔ X 11 i = tones .D) :=
    fun e => by rw [show X 1 i = X 11 i from (a.left i m).2 e]
  have v : mark (X 3 i) (X 4 i) → (X 4 i = tones .D ↔ X 14 i = tones .D) :=
    fun e => by rw [(a.right i m).2 e]
  constructor
  · exact ⟨d 0 (by omega),
      d 1 (by omega),
      d 2 (by omega),
      d 3 (by omega),
      d 4 (by omega),
      d 5 (by omega),
      d 6 (by omega),
      d 7 (by omega),
      d 8 (by omega),
      d 9 (by omega),
      d 10 (by omega),
      d 11 (by omega),
      d 12 (by omega),
      d 13 (by omega),
      d 14 (by omega)⟩
  refine ⟨(r 1 (by omega)).trans ?_,(r 4 (by omega)).trans ?_,?_,?_,?_,?_⟩
  · rw [a.one i m]
    exact (r 11 (by omega)).symm
  · rw [a.four i m]
    exact (r 14 (by omega)).symm
  · exact (root_ink f m 0 (by omega)).trans
      ((a.left i m).1.trans (root_ink f m 10 (by omega)).symm)
  · exact fun e => u ((root_ink f m 0 (by omega)).mp e)
  · exact (root_ink f m 3 (by omega)).trans
      ((a.right i m).1.trans (root_ink f m 13 (by omega)).symm)
  exact fun e => v ((root_ink f m 3 (by omega)).mp e)

def tri (G : Graph V) (x y z : V) := G.edge x y ∧ G.edge y z ∧ G.edge z x

theorem tri.turn (t : tri G x y z) : tri G y z x := ⟨t.2.1,t.2.2,t.1⟩

theorem actual (f : film G l Y X) (a : aligned X l) (t : tri G x y z) :
    Stitch.face (tape X x) (tape X y) (tape X z) :=
  ⟨point f a (f.table.2 _ _ t.1).1,point f a (f.table.2 _ _ t.2.1).1,
    point f a (f.table.2 _ _ t.2.2).1,RootClock.pair f t.1,RootClock.pair f t.2.1,
    RootClock.pair f t.2.2⟩

end Xinghan.Joint.Stitched
