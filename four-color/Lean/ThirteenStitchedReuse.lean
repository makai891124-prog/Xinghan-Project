import ThirteenStitchedContact

/-! 同一物理顶点跨两份实现复用两次分组及根区身份。 -/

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

open Xinghan.Joint.Stitch (away first later near far)

def match_at (X Z' : Nat → V → Color) (i : V) :=
  (first (tape X i) ↔ first (tape Z' i)) ∧
  (later (tape X i) ↔ later (tape Z' i)) ∧
  (away (tape X i) ↔ away (tape Z' i))

theorem at_vertex (p : Panel G v Y l tones α) (q : Panel G v Y l tones β)
    (bad : ¬DoubleUse G v) (h : alike (fly G v l Y α) (fly G v l Y β) l 0)
    (u : alike (fly G v l Y α) (fly G v l Y β) l 3) (m : i ∈ l) :
    match_at (fly G v l Y α) (fly G v l Y β) i := by
  have f := make_film p bad
  have g := make_film q bad
  unfold match_at first later away near far
  rw [(at_n f m 1 (by omega)).2.2,(at_n g m 1 (by omega)).2.2,
    (at_n f m 4 (by omega)).2.2,(at_n g m 4 (by omega)).2.2,
    root_ink f m 0 (by omega),root_ink g m 0 (by omega),
    root_ink f m 3 (by omega),root_ink g m 3 (by omega)]
  have a : mask (fly G v l Y α 1) i = mask (fly G v l Y β 1) i := h i m
  have b : mask (fly G v l Y α 4) i = mask (fly G v l Y β 4) i := u i m
  rw [a,b,(preserve p q bad 0 h i m).1,(preserve p q bad 3 u i m).1]
  simp only [iff_self, and_self]

theorem window.reuse (t : window X x y z)
    (a : match_at X Z' x) (b : match_at X Z' y) (c : match_at X Z' z) :
    window Z' x y z := by
  unfold window Stitch.site Stitch.scene Stitch.apart at t ⊢
  rw [← a.1,← b.1,← c.1,← a.2.1,← b.2.1,← c.2.1,← a.2.2,← b.2.2,← c.2.2]
  exact t

end Xinghan.Joint.Stitched
