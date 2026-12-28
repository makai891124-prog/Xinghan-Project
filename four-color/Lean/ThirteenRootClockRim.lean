import ThirteenRootClockProof

/-! 有向边权在第二、第四条边各贡献一，另外三条边贡献零。 -/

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

open Xinghan.Joint.Offset (arrow u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄)

noncomputable def value (X : Nat → V → Color) (x y : V) :=
  Offset.weight (tape X x) (tape X y)

def expected (o : Seat) : Int := if o = .q ∨ o = .s then 1 else 0

set_option maxHeartbeats 700000 in
theorem outside (f : film G l Y X) (o : Seat) :
    value X (Y o) (Y (Shadow.next o)) = expected o := by
  have h (t : Nat) (e : t ≤ 10) (j : Seat) := f.rim t e j
  simp only [value,Offset.weight,arrow,u₁,v₁,u₂,v₂,u₃,v₃,u₄,v₄,off,tape,
    h 0 (by omega),h 2 (by omega),h 3 (by omega),h 4 (by omega),
    h 6 (by omega),h 7 (by omega),h 8 (by omega)]
  cases o <;> simp [expected,Shadow.raw,role,Shadow.next,Shadow.atSeat,tones]

theorem rim_sum (f : film G l Y X) : lineSum (value X) (Ten.border Y) = 2 := by
  have a := outside f .p
  have b := outside f .q
  have c := outside f .r
  have d := outside f .s
  have e := outside f .t
  simp [lineSum,Ten.border,expected,Shadow.next] at *
  omega

theorem closed (f : film G l Y X) (a : same X l 0 10) (b : same X l 4 14)
    (s : stable X l) (r : RimLaw G.edge Y) : False := by
  have k := r (value X) (fun _ _ => Offset.reverse_weight _ _)
    (fun _ _ _ t u v => Offset.curl
      ⟨point f a b s (f.table.2 _ _ t).1,point f a b s (f.table.2 _ _ u).1,
       point f a b s (f.table.2 _ _ v).1,pair f t,pair f u,pair f v⟩)
  have n := rim_sum f
  omega

end Xinghan.Joint.RootClock
