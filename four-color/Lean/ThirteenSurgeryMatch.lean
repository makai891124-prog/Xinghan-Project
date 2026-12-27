import ThirteenBoundaryResult

/-! 从整数边值恢复面表的正反配对。先将净量为零的表分成相反的两半。 -/

namespace Xinghan.Joint.Surgery

open Xinghan.Joint.Stream Pulse Shore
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

def noLoops (E : List (Edge V)) := ∀ a b, (a,b) ∈ E → a ≠ b

theorem perm_total (m : E.Perm D) (W : V → V → Int) : total E W = total D W :=
  Ten.perm_sum (m.map _)

theorem matched {E : List (Edge V)} (h : noLoops E) (q : ∀ a b, flow E a b = 0) :
    ∃ L, E.Perm (L ++ L.map Prod.swap) := by
  match E with
  | [] => exact ⟨[],.refl _⟩
  | (a,b) :: E =>
    have ne := h a b List.mem_cons_self
    have p := q a b
    have o : unitEdge a b a b = 1 := by simp [unitEdge,unitOf,ne]
    rw [flow,total_cons,o] at p
    have n : 0 < flow E b a := by
      rw [flow_skew E b a,flow]
      omega
    let D := E.erase (b,a)
    have k : E.Perm ((b,a) :: D) := List.perm_cons_erase (positive_mem n)
    have clean : noLoops D := fun i j g =>
      h i j (List.mem_cons_of_mem _ (k.mem_iff.mpr (List.mem_cons_of_mem _ g)))
    have eq (i j) : flow D i j = 0 := by
      have w := q i j
      rw [flow,total_cons,perm_total k,total_cons,unit_skew i j a b] at w
      unfold flow
      omega
    obtain ⟨L,g⟩ := matched clean eq
    refine ⟨(a,b) :: L,?_⟩
    simp only [List.cons_append,List.map_cons,Prod.swap_prod_mk]
    exact (k.trans ((g.cons _).trans List.perm_middle.symm)).cons _
termination_by E.length
decreasing_by
  have k₀ := k.length_eq
  simp only [List.length_cons] at k₀ ⊢
  unfold D at k₀
  omega

end Xinghan.Joint.Surgery
