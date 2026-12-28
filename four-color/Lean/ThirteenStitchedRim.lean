import ThirteenStitchedFace

/-! 以两轮回返前一帧为零。外圈第一边与第四边各贡献一。 -/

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

open Xinghan.Joint.Stitch (arrow u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ near far first later)

noncomputable def value (X : Nat → V → Color) (x y : V) :=
  Stitch.weight (tape X x) (tape X y)

def expected (o : Seat) : Int := if o = .p ∨ o = .s then 1 else 0

theorem all_seats (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v) (t : Nat) (j : Seat) :
    fly G v l Y α t (Y j) = tones (Shadow.raw (role t j)) := by
  have e := (at_time p bad t).chart.read (role t j)
  have pos0 (i : Seat) : Shadow.atSeat .p i = i := by cases i <;> rfl
  simp only [Function.comp_apply,pos0,identifies] at e
  exact e

set_option maxHeartbeats 1100000 in
theorem border_weight (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v) (o : Seat) :
    value (fly G v l Y α) (Y o) (Y (Shadow.next o)) = expected o := by
  simp only [value,Stitch.weight,arrow,u₁,v₁,u₂,v₂,u₃,v₃,u₄,v₄,near,far,Offset.root,
    first,later,off,tape,all_seats p bad]
  cases o <;> simp [expected,Shadow.raw,role,Shadow.next,Shadow.atSeat,tones]

theorem rim_sum (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v) :
    lineSum (value (fly G v l Y α)) (Ten.border Y) = 2 := by
  have a := border_weight p bad .p
  have b := border_weight p bad .q
  have c := border_weight p bad .r
  have d := border_weight p bad .s
  have e := border_weight p bad .t
  simp [lineSum,Ten.border,expected,Shadow.next] at *
  omega

end Xinghan.Joint.Stitched
