import FourteenBinaryRowsPair

/-! 暴露的跨边只影响一行。先解去掉该行的系统，再沿这一条边修正它。 -/

namespace Xinghan.Joint.BinaryRows

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Joint.Gauge
open Xinghan.Joint.Eliminate (validFaces)
open Xinghan.Joint.StripFlow (sheet)
variable {μ h h₁ : V → Bool} {A : V → Prop} {r : List (Face V)} {f : Face V}

noncomputable def toggle (W : V → V → Int) (x y : V) (i j : V) :=
  if (i=x ∧ j=y) ∨ (i=y ∧ j=x) then W i j + 1 else W i j

theorem legal (a : basic μ W) (u : μ x ≠ μ y) : basic μ (toggle W x y) := by
  constructor
  · intro i j
    have h := a.1 i j
    unfold toggle
    grind only
  intro i j e
  have h := a.2 _ _ e
  unfold toggle
  grind only

theorem unchanged (p : (x,y) ∉ D) (q : (y,x) ∉ D) :
    total D (toggle W x y) = total D W := by
  unfold total
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨i,j⟩ h
  dsimp only [toggle]
  grind only

theorem local_edit (nd : D.Nodup) (p : (x,y) ∈ D) (q : (y,x) ∉ D) :
    total D (toggle W x y) = total D W + 1 := by
  have u := List.perm_cons_erase p
  have h := (List.nodup_cons.mp (u.nodup_iff.mp nd)).1
  have l : (y,x) ∉ D.erase (x,y) := fun t => q (u.mem_iff.mpr (List.mem_cons_of_mem _ t))
  rw [Surgery.perm_total u,Surgery.perm_total u W,total_cons,total_cons,unchanged h l]
  simp [toggle]
  omega

theorem patch (p : (x,y) ∈ sides f) (q : (y,x) ∉ (f::ts).flatMap sides)
    (u : μ x ≠ μ y) (nd : ((f::ts).flatMap sides).Nodup) (a : feasible μ ts) :
    feasible μ (f::ts) := by
  obtain ⟨W,b,h⟩ := a
  by_cases e : row W f % 2 = 0
  · exact ⟨W,b,fun t r => (List.mem_cons.mp r).elim (fun k => k ▸ e) (h t)⟩
  rw [List.flatMap_cons] at nd q
  have j := List.nodup_append.mp nd
  refine ⟨toggle W x y,legal b u,?_⟩
  intro g r
  rcases List.mem_cons.mp r with rfl|r
  · unfold row at *
    rw [local_edit j.1 p (fun k => q (List.mem_append_left _ k))]
    omega
  have i : (x,y) ∉ sides g := fun z => j.2.2 _ p _ (List.mem_flatMap.mpr ⟨_,r,z⟩) rfl
  have l : (y,x) ∉ sides g := fun z => q (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,r,z⟩))
  unfold row
  rw [unchanged i l]
  exact h g r

end Xinghan.Joint.BinaryRows
