import ThirteenStitchedReuse

/-! 两次十步回返相距三步。得到一个表中顶点，对所有相同分组实现均有同一个单向蕴含。 -/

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

theorem carry (f : film G l Y X) (a : aligned X l) (t : tri G x y z)
    (w : window X x y z) (h : X 4 x = tones .C) : X 11 x = tones .C := by
  have m := (f.table.2 _ _ t.1).1
  exact (RootClock.c_bit f m 11 (by omega)).mp
    (Stitch.carries (actual f a t) w ((RootClock.c_bit f m 4 (by omega)).mpr h))

def force (G : Graph V) (v : V) (l : List V) (Y : Seat → V) (X : Nat → V → Color) (x : V) :=
  ∀ β, Panel G v Y l tones β →
    alike X (fly G v l Y β) l 0 → alike X (fly G v l Y β) l 3 →
    aligned (fly G v l Y β) l →
    fly G v l Y β 4 x = tones .C → fly G v l Y β 11 x = tones .C

theorem witness (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts) (e : returned (fly G v l Y α) l 1)
    (f : returned (fly G v l Y α) l 4) :
    ∃ x y z, occurs ts x y z ∧ x ∈ l ∧ changed (fly G v l Y α) x ∧
      force G v l Y (fly G v l Y α) x := by
  obtain ⟨x,y,z,o,w,b⟩ := contact p bad m (line_up p bad e f)
  have t := o.real m
  have mx := (p.finite.2 _ _ t.1).1
  have my := (p.finite.2 _ _ t.2.1).1
  have mz := (p.finite.2 _ _ t.2.2).1
  refine ⟨x,y,z,o,mx,b,?_⟩
  intro β q h u a
  exact carry (make_film q bad) a t (w.reuse (at_vertex p q bad h u mx)
    (at_vertex p q bad h u my) (at_vertex p q bad h u mz))

end Xinghan.Joint.Stitched
