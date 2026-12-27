import ThirteenFaceWeightSlots

/-! 重放剥面顺序时，把同一个整数写回同一面的三个有向边位置。 -/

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

theorem restore (p : realFace G t) (nd : (fs.flatMap sides).Nodup)
    (h : t ∈ fs) (m : (x,y) ∈ sides t) {ts : List (Face V)} {n : Int}
    (q : ∀ a b, flow (ts.flatMap sides) a b = n * flow (sides t) a b)
    (k : weights (rest fs x y) (difference D ts) T) :
    weights fs D (addOn T t n) := by
  constructor
  · intro a b o
    have e : (a,b) ∉ (rest fs x y).flatMap sides := by
      intro d
      obtain ⟨r,l,j⟩ := List.mem_flatMap.mp d
      exact o (List.mem_flatMap.mpr ⟨_,(belongs.mp l).1,j⟩)
    have d : (a,b) ∉ sides t := fun u => o (List.mem_flatMap.mpr ⟨_,h,u⟩)
    rw [addOn,k.away _ _ e,ite_eq_right d,Int.add_zero]
  · intro r l a b u v g f
    unfold addOn
    by_cases e : r = t
    · subst r
      rw [ite_eq_left g,ite_eq_left f,k.away _ _ (vanished nd h m g),k.away _ _ (vanished nd h m f)]
    have c : r ∈ rest fs x y := belongs.mpr ⟨l,fun j => e (one_owner nd l h j m)⟩
    have w : (a,b) ∉ sides t := fun j => e (one_owner nd l h g j)
    have z : (u,v) ∉ sides t := fun j => e (one_owner nd l h f j)
    rw [ite_eq_right w,ite_eq_right z,k.same _ c a b u v g f]
  intro a b
  rw [add_flow p,k.net,difference_flow,q]
  omega

end Xinghan.Joint.FaceWeight
