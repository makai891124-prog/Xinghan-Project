import ThirteenFaceWeightFacial

/-! 在某条有向实边上增减一个整数，同一面的三边总读数恰按净出现次数线性改变。 -/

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

noncomputable def adjust (W : V → V → Int) (x y : V) (n : Int) :=
  fun i j => W i j + n * unitEdge x y i j

theorem adjust_skew (p : skew W) (x y : V) (n : Int) : skew (adjust W x y n) := by
  intro i j
  unfold adjust
  rw [p i j,unit_skew x y i j,Int.mul_neg]
  omega

theorem adjust_total (W : V → V → Int) (x y : V) (n : Int) (E : List (Edge V)) :
    total E (adjust W x y n) = total E W + n * flow E x y := by
  unfold flow
  induction E with
  | nil => simp [total]
  | cons e E ih =>
    obtain ⟨i,j⟩ := e
    rw [total_cons,total_cons,total_cons,ih,Int.mul_add]
    unfold adjust at *
    omega

def prices (fs : List (Face V)) (cost : Face V → Int) (W : V → V → Int) :=
  skew W ∧ ∀ t ∈ fs, total (sides t) W = cost t

theorem reprice (v : validFaces G fs) (nd : (fs.flatMap sides).Nodup)
    (h : t ∈ fs) (m : (x,y) ∈ sides t) (n : (y,x) ∉ fs.flatMap sides)
    (p : prices (rest fs x y) cost W) :
    prices fs cost (adjust W x y (cost t - total (sides t) W)) := by
  refine ⟨adjust_skew p.1 _ _ _,?_⟩
  intro r k
  rw [adjust_total]
  by_cases e : (x,y) ∈ sides r
  · have b := one_owner nd h k m e
    subst r
    rw [unit_on (v _ h) m,Int.mul_one]
    omega
  have r₀ : r ∈ rest fs x y := belongs.mpr ⟨k,e⟩
  rw [unused (rest_missing n r r₀),Int.mul_zero,Int.add_zero,p.2 _ r₀]

end Xinghan.Joint.Calibration
