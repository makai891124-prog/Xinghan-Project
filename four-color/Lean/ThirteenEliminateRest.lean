import ThirteenEliminateOpen

/-! 去掉含指定有向边的那一面，保留子表的唯一性、最小性和其余各边。 -/

namespace Xinghan.Joint.Eliminate

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore LiftWalk TableCore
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


variable {J₀ : Face V → Prop}

theorem filtered_sides (fs : List (Face V)) (J₀ : Face V → Prop) :
    ((take fs J₀).flatMap sides).Sublist (fs.flatMap sides) := by
  induction fs with
  | nil => exact List.Sublist.refl _
  | cons t fs ih =>
    unfold take at *
    rw [List.filter_cons,List.flatMap_cons]
    split
    · rw [List.flatMap_cons]
      exact ih.append_left _
    exact ih.trans (List.sublist_append_right _ _)

theorem take_whole (m : ∀ i ∈ fs, J₀ i) : take fs J₀ = fs :=
  List.filter_eq_self.mpr fun _ p => decide_eq_true (m _ p)

noncomputable def rest (fs : List (Face V)) (x y : V) :=
  take fs (fun i => (x,y) ∉ sides i)

theorem rest_length (nd : (fs.flatMap sides).Nodup) (m : (x,y) ∈ fs.flatMap sides) :
    fs.length = (rest fs x y).length + 1 := by
  induction fs with
  | nil => cases m
  | cons t fs ih =>
    rw [List.flatMap_cons] at nd m
    obtain ⟨_,k,d⟩ := List.nodup_append.mp nd
    by_cases h : (x,y) ∈ sides t
    · have s : take fs (fun i => (x,y) ∉ sides i) = fs := by
        apply take_whole
        intro i p
        exact fun r => d _ h _ (List.mem_flatMap.mpr ⟨i,p,r⟩) rfl
      have u : rest (t :: fs) x y = rest fs x y := by simp [rest,take,h]
      rw [u,rest,s,List.length_cons]
    have u : rest (t :: fs) x y = t :: rest fs x y := by simp [rest,take,h]
    have eq := ih k ((List.mem_append.mp m).resolve_left h)
    rw [u,List.length_cons,List.length_cons,eq]

theorem rest_missing (n : (y,x) ∉ fs.flatMap sides) :
    ∀ i ∈ rest fs x y, ¬uses i x y := by
  intro i h
  have k := belongs.mp h
  exact fun p => n (List.mem_flatMap.mpr ⟨i,k.1,p.resolve_left k.2⟩)

end Xinghan.Joint.Eliminate
