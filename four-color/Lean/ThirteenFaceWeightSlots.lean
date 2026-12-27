import ThirteenFaceWeightSigned

/-! 一个有向边位置只对应表中的一个面。系数写在该面的每条边上，正反两个读数之差复原给定整数流。 -/

namespace Xinghan.Joint.FaceWeight

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore LiftWalk TableCore Eliminate Disc Observed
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

structure weights (fs : List (Face V)) (D : List (Edge V)) (T : V → V → Int) : Prop where
  away : ∀ a b, (a,b) ∉ fs.flatMap sides → T a b = 0
  same : ∀ t ∈ fs, ∀ i j u v, (i,j) ∈ sides t → (u,v) ∈ sides t → T i j = T u v
  net : ∀ i j, T i j - T j i = flow D i j

noncomputable def addOn (T : V → V → Int) (t : Face V) (n : Int) (a b : V) :=
  T a b + if (a,b) ∈ sides t then n else 0

theorem add_flow (p : realFace G t) (T : V → V → Int) (n : Int) (a b : V) :
    addOn T t n a b - addOn T t n b a = T a b - T b a + n * flow (sides t) a b := by
  unfold addOn
  by_cases h : (a,b) ∈ sides t
  · rw [unit_on p h,ite_eq_left h,ite_eq_right (only_one p h),Int.mul_one]
    omega
  rw [ite_eq_right h]
  by_cases k : (b,a) ∈ sides t
  · rw [flow_skew,unit_on p k,ite_eq_left k,Int.mul_neg,Int.mul_one]
    omega
  rw [unused (show ¬uses t a b from fun r => r.elim h k),ite_eq_right k,Int.mul_zero]
  omega

theorem vanished (nd : (fs.flatMap sides).Nodup) (h : t ∈ fs) (m : (x,y) ∈ sides t)
    (p : (a,b) ∈ sides t) : (a,b) ∉ (rest fs x y).flatMap sides := by
  intro e
  obtain ⟨u,k,n⟩ := List.mem_flatMap.mp e
  obtain ⟨w,g⟩ := belongs.mp k
  have := one_owner nd h w p n
  subst u
  exact g m

end Xinghan.Joint.FaceWeight
