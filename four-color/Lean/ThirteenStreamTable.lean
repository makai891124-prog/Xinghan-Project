import ThirteenStreamPass

/-! 从有向面表按重数取一顶点的对边，再去掉经过指定邻点的边。 -/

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

noncomputable def traceAt (x a b c : V) : List (Edge V) :=
  if a = x then [(b,c)] else []

noncomputable def around (x : V) (t : Face V) :=
  traceAt x t.1 t.2.1 t.2.2 ++ traceAt x t.2.1 t.2.2 t.1 ++ traceAt x t.2.2 t.1 t.2.1

noncomputable def linkTable (fs : List (Face V)) (x : V) := fs.flatMap (around x)

noncomputable def dropEnd (E : List (Edge V)) (y : V) :=
  E.filter fun e => decide (e.1 ≠ y ∧ e.2 ≠ y)

noncomputable def shore (fs : List (Face V)) (x y : V) := dropEnd (linkTable fs x) y

theorem table_cons (x : V) (t : Face V) (fs : List (Face V)) :
    linkTable (t :: fs) x = around x t ++ linkTable fs x := List.flatMap_cons

theorem mem_trace : (a,b) ∈ traceAt x u v z ↔ u = x ∧ a = v ∧ b = z := by
  unfold traceAt
  split <;> simp_all

theorem mem_table : (a,b) ∈ linkTable fs x ↔ CyclicFace fs x a b := by
  unfold linkTable
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨i,j,k⟩,m,r⟩
    simp only [around,List.mem_append,mem_trace] at r
    unfold CyclicFace
    grind only
  rintro (m|m|m)
  · exact ⟨_,m,by simp [around,traceAt]⟩
  · exact ⟨_,m,by simp [around,traceAt]⟩
  exact ⟨_,m,by simp [around,traceAt]⟩

theorem mem_shore : (a,b) ∈ shore fs x y ↔ CyclicFace fs x a b ∧ a ≠ y ∧ b ≠ y := by
  simp only [shore,dropEnd,List.mem_filter,mem_table,decide_eq_true_eq]

theorem trace_sum (x a b c : V) (W : V → V → Int) :
    total (traceAt x a b c) W = if a = x then W b c else 0 := by
  unfold traceAt
  split <;> simp [total]

end Xinghan.Joint.Stream
