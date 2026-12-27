import ThirteenStreamTable

/-! 顶点不在五边界时，其全部对边表在每一个切口守恒。 -/

namespace Xinghan.Joint.Stream

open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

noncomputable def gate (x : V) (K : V → Prop) (e : Edge V) : Int :=
  (if e.1 = x then unitOf (K e.2) else 0) - (if e.2 = x then unitOf (K e.1) else 0)

theorem at_corner (x : V) (K : V → Prop) (t : Face V) :
    out (around x t) K = ((sides t).map (gate x K)).sum := by
  obtain ⟨a,b,c⟩ := t
  simp only [out,around,total_append,trace_sum,diff,sides,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,gate]
  grind only

theorem whole_link (x : V) (K : V → Prop) (fs : List (Face V)) :
    out (linkTable fs x) K = ((fs.flatMap sides).map (gate x K)).sum := by
  induction fs with
  | nil => rfl
  | cons t _ ih =>
    rw [table_cons,out,total_append,List.flatMap_cons,List.map_append,
      List.sum_append,←at_corner,←ih]
    rfl

theorem at_zero (surf : Surface G.edge Y fs) (no : ∀ i, Y i ≠ x) (K : V → Prop) :
    out (linkTable fs x) K = 0 := by
  have rev (a b : V) : gate x K (a,b) = - gate x K (b,a) := by simp only [gate]; omega
  have bd : ((border Y).map (gate x K)).sum = 0 := by simp [border,gate,no]
  obtain ⟨_,ins,ord⟩ := surf
  rw [whole_link,Ten.perm_sum (ord.map _),List.map_append,List.sum_append,List.map_append,
    List.sum_append,Ten.sum_opposite _ rev,bd]
  omega

noncomputable def apart (y : V) (W : V → V → Int) (a b : V) :=
  if a ≠ y ∧ b ≠ y then W a b else 0

theorem drop_total (E : List (Edge V)) (y : V) (W : V → V → Int) :
    total (dropEnd E y) W = total E (apart y W) := by
  induction E with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a,b⟩ := p
    unfold dropEnd at *
    rw [List.filter_cons,total_cons]
    split
    · rename_i h
      have m : a ≠ y ∧ b ≠ y := of_decide_eq_true h
      rw [total_cons,ih,apart,ite_eq_left m]
    rename_i h
    have m : ¬(a ≠ y ∧ b ≠ y) := fun n => h (decide_eq_true n)
    rw [ih,apart,ite_eq_right m,Int.zero_add]

end Xinghan.Joint.Stream
