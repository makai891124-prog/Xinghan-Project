import ThirteenMeetingsResult

/-! 净流相同的两张有向边表，在任意反对称整数读数下总和相同。 -/

namespace Xinghan.Joint.Cover

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Collapse Xinghan.Joint.Excursion
open Xinghan.Joint.FillRim (triangular)
variable {K M R : V → Prop} {m n : V}

open Xinghan.Joint.Meetings
open Xinghan.Joint.Crossing (skew)
open Xinghan.Flux (Integrates)
variable {rows : List (List (Edge V))}

noncomputable def trim (D : List (Edge V)) := D.filter fun e => decide (e.1 ≠ e.2)

theorem trim_clean (D : List (Edge V)) : Surgery.noLoops (trim D) := by
  intro i j m
  exact of_decide_eq_true (List.mem_filter.mp m).2

theorem trim_total (D : List (Edge V)) (p : skew W) : total (trim D) W = total D W := by
  induction D with
  | nil => rfl
  | cons e D ih =>
    obtain ⟨i,j⟩ := e
    by_cases q : i = j
    · subst j
      simp [trim,p.diag,total_cons] at ih ⊢
      exact ih
    rw [show trim ((i,j)::D) = (i,j)::trim D by simp [trim,q],total_cons,total_cons,ih]

theorem same_total (p : skew W) (e : ∀ i j, flow D i j = flow E i j) :
    total D W = total E W := by
  obtain ⟨m,n,h⟩ := Eliminate.opposite_zeros (trim_clean D) (trim_clean E) (by
    intro i j
    rw [flow,flow,trim_total _ (unit_skew _ _),trim_total _ (unit_skew _ _)]
    exact e i j)
  have t := Surgery.perm_total h W
  rw [total_append,total_append,total_append,total_append,Hexagon.swap_sum _ p,
    Hexagon.swap_sum _ p,trim_total _ p,trim_total _ p] at t
  omega

theorem additive_zero (p : skew W) : additive (fun D => total D W = 0) := by
  refine ⟨rfl,?_⟩
  intro D E F m n h
  rw [same_total (E := D ++ E) p (fun i j => (h i j).trans (net_add D E i j).symm),
    total_append,m,n,Int.add_zero]

end Xinghan.Joint.Cover
