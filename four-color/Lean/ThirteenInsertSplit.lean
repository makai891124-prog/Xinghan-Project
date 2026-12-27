import ThirteenInsertForm

/-! 沿一条新弦切开无弦圈，两条弧在旧边上的净流支撑不交。 -/

namespace Xinghan.Joint.Insert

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
open Xinghan.Joint.Cover
open Xinghan.Joint.FillRim (addEdge add_support)
variable {fs ts us : List (functional V)} {f g q : functional V} {I J : fieldOf V} {o : V}

theorem one_side (t : peripheral G s (A ++ B)) (i j : V) :
    flow A i j = 0 ∨ flow B i j = 0 := by
  by_cases p : flow A i j = 0
  · exact .inl p
  right
  apply Classical.byContradiction
  intro q
  have k := (List.nodup_append.mp (distinct_of_map (k := Prod.fst) t.simple)).2.2
  rcases net_mem p with a|a <;> rcases net_mem q with b|b
  · exact k _ a _ b rfl
  · exact no_back t (List.mem_append_left _ a) (List.mem_append_right _ b)
  · exact no_back t (List.mem_append_left _ a) (List.mem_append_right _ b)
  exact k _ a _ b rfl

theorem compare_old (t : peripheral G s (A ++ B)) (m : G.edge i j) (e : ¬G.edge x y) :
    (total ((y,x)::A) (unitEdge i j)).natAbs + (total ((x,y)::B) (unitEdge i j)).natAbs =
    (total (A ++ B) (unitEdge i j)).natAbs := by
  have a : ¬(x = i ∧ y = j) := by rintro ⟨rfl,rfl⟩; contradiction
  have b : ¬(y = i ∧ x = j) := by rintro ⟨rfl,rfl⟩; exact e (G.symm m)
  have k : unitEdge i j x y = 0 := by simp [unitEdge,unitOf,a,b]
  rw [total_cons,total_cons,total_append,unit_skew i j y x,k]
  rcases one_side t i j with p|p <;> unfold flow at p <;> simp [p]

theorem new_edge_load (k : Travel G.edge x y A) (n : ¬G.edge i j) :
    (total ((y,x)::A) (unitEdge i j)).natAbs ≤ 1 := by
  have z : total A (unitEdge i j) = 0 :=
    (total_on (T := fun _ _ => 0) (fun _ _ m =>
      ignore_edge n (Eliminate.travel_uses k _ _ m))).trans (total_zero _)
  rw [total_cons,z,Int.add_zero,unitEdge]
  have a := unit_bounds (y = i ∧ x = j)
  have b := unit_bounds (x = i ∧ y = j)
  omega

end Xinghan.Joint.Insert
