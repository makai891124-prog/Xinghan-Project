import ThirteenFaceWeightCopies

/-! 负系数只需将同一面反向，保持每条边上的整数差。 -/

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

theorem reverse_three (x y z i j : V) :
    flow (sides (x,z,y)) i j = - flow (sides (x,y,z)) i j := by
  simp only [sides,flow,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rw [unit_skew i j x z,unit_skew i j z y,unit_skew i j y x]
  omega

theorem signed (p : realFace G t) (n : Int) :
    ∃ ts, validFaces G ts ∧ ∀ i j, flow (ts.flatMap sides) i j = n * flow (sides t) i j := by
  by_cases k : 0 ≤ n
  · obtain ⟨ts,m,h⟩ := multiple p n.toNat
    exact ⟨ts,m,fun i j => by rw [h,Int.toNat_of_nonneg k]⟩
  obtain ⟨x,y,z⟩ := t
  have r : realFace G (x,z,y) := ⟨G.symm p.2.2,G.symm p.2.1,G.symm p.1⟩
  obtain ⟨ts,m,h⟩ := multiple r (-n).toNat
  refine ⟨ts,m,fun i j => ?_⟩
  rw [h,Int.toNat_of_nonneg (by omega),reverse_three,Int.neg_mul_neg]

theorem one_owner (nd : (fs.flatMap sides).Nodup)
    (h : t ∈ fs) (k : t' ∈ fs) (m : (x,y) ∈ sides t) (n : (x,y) ∈ sides t') :
    t = t' := by
  induction fs with
  | nil => cases h
  | cons g fs ih =>
    obtain ⟨_,u,d⟩ := List.nodup_append.mp (show (sides g ++ fs.flatMap sides).Nodup from nd)
    rcases List.mem_cons.mp h with e|l <;> rcases List.mem_cons.mp k with f|o
    · exact e.trans f.symm
    · subst t
      exact (d _ m _ (List.mem_flatMap.mpr ⟨_,o,n⟩) rfl).elim
    · subst t'
      exact (d _ n _ (List.mem_flatMap.mpr ⟨_,l,m⟩) rfl).elim
    exact ih u l o

end Xinghan.Joint.FaceWeight
