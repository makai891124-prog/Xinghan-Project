import ThirteenSmallControlOnce

/-! 按分量内外分面，分别得到两张有向边表。 -/

namespace Xinghan.Joint.SmallControl

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split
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


variable {t r : Face V} {s₀ : List (Face V)}

theorem arc_subset (J : V → Prop) (t : Face V) :
    Shore.arc J (fun _ => True) t ⊆ sides t := by
  obtain ⟨a,b,c⟩ := t
  rintro ⟨x,y⟩ h
  simp only [Shore.arc,List.mem_append,mem_draw] at h
  simp only [sides,List.mem_cons,Prod.mk.injEq]
  grind only

theorem arc_len (J : V → Prop) (t : Face V) :
    (Shore.arc J (fun _ => True) t).length ≤ 1 := by
  obtain ⟨a,b,c⟩ := t
  simp only [Shore.arc,Shore.draw,List.length_append]
  grind only [List.length_cons,List.length_nil]

theorem trace_once (J : V → Prop) (nd : (fs.flatMap sides).Nodup) :
    (Interface.trace fs J).Nodup := by
  unfold Interface.trace
  induction fs with
  | nil => exact List.nodup_nil
  | cons t s ih =>
    rw [List.flatMap_cons] at nd
    rw [belt_cons]
    obtain ⟨_,n,h⟩ := List.nodup_append.mp nd
    refine List.nodup_append.mpr ⟨?_,ih n,?_⟩
    · generalize ht : Shore.arc J (fun _ => True) t = l
      have m := arc_len J t
      rw [ht] at m
      cases l with
      | nil => exact List.nodup_nil
      | cons a l =>
        have k : l = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at m; omega)
        simp [k]
    intro i p j q
    obtain ⟨z,a,b⟩ := List.mem_flatMap.mp q
    exact h i (arc_subset _ _ p) j (List.mem_flatMap.mpr ⟨_,a,arc_subset _ _ b⟩)

theorem arc_both (J : V → Prop) (t : Face V)
    (no : ¬(J t.1 ∧ J t.2.1 ∧ J t.2.2)) :
    (Shore.arc J (fun _ => True) t).length +
      (Shore.arc (fun i => ¬J i) (fun _ => True) t).length =
    if J t.1 ∨ J t.2.1 ∨ J t.2.2 then 1 else 0 := by
  simp only [Shore.arc,Shore.draw,List.length_append]
  grind only [List.length_cons,List.length_nil]

end Xinghan.Joint.SmallControl
