import ThirteenRootClockTape

/-! 固定同一个底图，三角面的每个角共用时序。根区只须在第二个窗口保留。 -/

namespace Xinghan.Joint.RootClock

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

def stable (X : Nat → V → Color) (l : List V) :=
  ∀ i ∈ l, (mark (X 3 i) (X 4 i) ↔ mark (X 13 i) (X 14 i)) ∧
    (mark (X 3 i) (X 4 i) → X 4 i = X 14 i)

theorem point (f : film G l Y X) (a : same X l 0 10) (b : same X l 4 14)
    (s : stable X l) (m : i ∈ l) : Offset.regular (tape X i) := by
  have d (t : Nat) (k : t ≤ 14) := (at_n f m t k).1
  have r (t : Nat) (k : t ≤ 14) := (at_n f m t k).2.2
  have u : mark (X 3 i) (X 4 i) → (X 4 i = tones .D ↔ X 14 i = tones .D) :=
    fun e => by rw [(s i m).2 e]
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
  refine ⟨(r 0 (by omega)).trans ?_,(r 4 (by omega)).trans ?_,?_,?_⟩
  · rw [a i m]
    exact (r 10 (by omega)).symm
  · rw [b i m]
    exact (r 14 (by omega)).symm
  · exact (root_ink f m 3 (by omega)).trans ((s i m).1.trans (root_ink f m 13 (by omega)).symm)
  exact fun e => u ((root_ink f m 3 (by omega)).mp e)

theorem pair (f : film G l Y X) (e : G.edge x y) : Offset.edge (tape X x) (tape X y) := by
  obtain ⟨m,n⟩ := f.table.2 _ _ e
  have h (k : Nat) (a : k ≤ 14) (i : Ink) :
      ¬ (X k x = tones i ∧ X k y = tones i) :=
    fun b => f.good k a _ _ e (b.1.trans b.2.symm)
  have g (k : Nat) (a : k ≤ 14) :=
    show ¬(off (tape X x k) (tape X x (k+1)) (tape X x (k+2)) ∧
      off (tape X y k) (tape X y (k+1)) (tape X y (k+2))) from
    fun b => h k a .A ⟨(at_n f m k a).2.1.mp b.1,(at_n f n k a).2.1.mp b.2⟩
  constructor
  · exact ⟨h 0 (by omega) .C,h 0 (by omega) .B,
      h 0 (by omega) .D,
      h 1 (by omega) .D,
      h 2 (by omega) .D,
      h 3 (by omega) .D,
      h 4 (by omega) .D,
      h 5 (by omega) .D,
      h 6 (by omega) .D,
      h 7 (by omega) .D,
      h 8 (by omega) .D,
      h 9 (by omega) .D,
      h 10 (by omega) .D,
      h 11 (by omega) .D,
      h 12 (by omega) .D,
      h 13 (by omega) .D,
      h 14 (by omega) .D⟩
  exact ⟨g 0 (by omega),
    g 1 (by omega),
    g 2 (by omega),
    g 3 (by omega),
    g 4 (by omega),
    g 5 (by omega),
    g 6 (by omega),
    g 7 (by omega),
    g 8 (by omega),
    g 9 (by omega),
    g 10 (by omega),
    g 11 (by omega),
    g 12 (by omega),
    g 13 (by omega),
    g 14 (by omega)⟩

end Xinghan.Joint.RootClock
