import ThirteenEliminateTree

/-! 任取非空剩余面表，必有一个出现一次且无反向的边。 -/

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

theorem filter_minimal (m : minimalFlow fs) (J₀ : Face V → Prop) :
    minimalFlow (take fs J₀) := by
  intro K n t u v
  have e : take (take fs J₀) K = take fs (fun i => K i ∧ J₀ i) := by
    simp only [take,List.filter_filter]
    apply List.filter_congr
    intro i _
    simp
  rw [e] at n
  exact m _ n t (belongs.mp u).1 ⟨v,(belongs.mp u).2⟩

theorem open_flow (m : minimalFlow fs) (p : fs ≠ []) :
    ∃ x y, 0 < flow (fs.flatMap sides) x y := by
  apply Classical.byContradiction
  intro no
  have h (x y : V) : flow (fs.flatMap sides) x y = 0 := by
    have r : ¬0 < flow (fs.flatMap sides) x y := fun n => no ⟨_,_,n⟩
    have l : ¬0 < flow (fs.flatMap sides) y x := fun n => no ⟨_,_,n⟩
    have := flow_skew (fs.flatMap sides) x y
    omega
  have t : take fs (fun _ => True) = fs := by simp [take]
  obtain ⟨i,z⟩ := List.exists_mem_of_ne_nil fs p
  exact m (fun _ => True) (by rw [t]; exact h) i z trivial

theorem no_return (nd : E.Nodup) (p : 0 < flow E x y) : (y,x) ∉ E := by
  intro n
  have ne : x ≠ y := fun e => by subst y; have := flow_skew E x x; omega
  have h := List.perm_cons_erase (positive_mem p)
  have k := List.perm_cons_erase (show (y,x) ∈ E.erase (x,y) by
    exact (List.mem_erase_of_ne (by simp [ne,ne.symm])).mpr n)
  have g := one_way (a := y) (b := x)
    (show (x,y) ∉ (E.erase (x,y)).erase (y,x) from fun m =>
      nd.not_mem_erase (List.mem_of_mem_erase m))
  have b := flow_skew ((E.erase (x,y)).erase (y,x)) x y
  have t : unitEdge x y x y = 1 := by simp [unitEdge,unitOf,ne]
  unfold flow at *
  rw [perm_total h,total_cons,t,perm_total k,total_cons,unit_skew x y y x,t] at p
  omega

end Xinghan.Joint.Eliminate
