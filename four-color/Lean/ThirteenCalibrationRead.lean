import ThirteenCalibrationPrescribe

/-! 定向函数在同一三角形的正反两向给出相反数。用绝对值把最短表上的读数搬到任意实际三角形上。 -/

namespace Xinghan.Joint.Calibration

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore LiftWalk TableCore Eliminate Disc Observed FaceWeight
open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K J M N : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

variable {t t' : Face V} {π : V → V}

variable {cost : Face V → Int} {ts : List (Face V)}

theorem three_sum (W : V → V → Int) (a b c : V) :
    total (sides (a,b,c)) W = W a b + W b c + W c a := by
  simp [total,sides,Int.add_assoc]

theorem cyclic_sum (W : V → V → Int) (a b c : V) :
    total (sides (a,b,c)) W = total (sides (b,c,a)) W := by
  rw [three_sum, three_sum]
  omega

theorem reverse_sum (p : skew W) (a b c : V) :
    total (sides (a,b,c)) W = -total (sides (b,a,c)) W := by
  rw [three_sum,three_sum,p a b,p b c,p c a]
  omega

structure unsigned (cost : Face V → Int) : Prop where
  pos : ∀ t, 0 ≤ cost t
  cyc : ∀ a b c, cost (a,b,c) = cost (b,c,a)
  rev : ∀ a b c, cost (a,b,c) = cost (b,a,c)

theorem prices.read (p : prices fs cost W) (u : unsigned cost)
    (h : CyclicFace fs a b c) : total (sides (a,b,c)) W = cost (a,b,c) := by
  rcases h with h|h|h
  · exact p.2 _ h
  · rw [cyclic_sum,u.cyc,p.2 _ h]
  rw [←cyclic_sum W c a b,←u.cyc c a b,p.2 _ h]

theorem prices.bound (p : prices fs cost W) (u : unsigned cost)
    (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (m : realFace (cut (reduced G v fs) v) t) : total (sides t) W ≤ cost t := by
  obtain ⟨a,b,c⟩ := t
  rcases facial w q m with h|h
  · exact Int.le_of_eq (p.read u h)
  rw [reverse_sum p.1,p.read u h,u.rev a b c]
  have := u.pos (b,a,c)
  omega

end Xinghan.Joint.Calibration
