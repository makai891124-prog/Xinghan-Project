import ThirteenPeripheryAdd

/-! 在闭走中只记各条边的起点。拆开连续片段时需要补上最后一点。 -/

namespace Xinghan.Joint.Periphery

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

def nodes (D : List (Edge V)) := D.map Prod.fst
def avoids (D : List (Edge V)) (S : V → Prop) := ∀ i ∈ nodes D, ¬S i
def meeting (D : List (Edge V)) (x y : V) := (x,y) ∈ D ∨ (y,x) ∈ D

theorem nodes_cons (x y : V) (D : List (Edge V)) : nodes ((x,y) :: D) = x :: nodes D := rfl

theorem nodes_add (A B : List (Edge V)) : nodes (A ++ B) = nodes A ++ nodes B :=
  List.map_append

theorem avoids_add : avoids (A ++ B) S ↔ avoids A S ∧ avoids B S := by
  simp [avoids,nodes_add,or_imp,forall_and]

theorem avoids_cons : avoids ((x,y) :: D) S ↔ ¬S x ∧ avoids D S := by
  simp [avoids,nodes_cons]

theorem at_source (m : (x,y) ∈ D) : x ∈ nodes D := List.mem_map.mpr ⟨_,m,rfl⟩

theorem starts (h : Travel G.edge a b D) (d : D ≠ []) : a ∈ nodes D := by
  cases h with
  | here => contradiction
  | next => exact List.mem_cons_self

theorem finishes (h : Travel G.edge a b D) (m : (i,j) ∈ D) : j ∈ nodes D ∨ j = b := by
  induction h with
  | here => cases m
  | @next x y z D e k ih =>
    rw [nodes_cons,List.mem_cons]
    rcases List.mem_cons.mp m with l|l
    · have t : j = y := congrArg Prod.snd l
      cases k with
      | here => exact .inr t
      | next => exact .inl (.inr (List.mem_cons.mpr (.inl t)))
    exact (ih l).imp_left Or.inr

theorem arrived (h : Travel G.edge a a D) (m : (i,j) ∈ D) : j ∈ nodes D :=
  (finishes h m).elim id fun e => e.symm ▸ starts h (List.ne_nil_of_mem m)

theorem located (s₀ : Supports G s) (h : Travel G.edge a a D) (m : x ∈ nodes D) : x ∈ s := by
  obtain ⟨⟨i,j⟩,t,rfl⟩ := List.mem_map.mp m
  exact (s₀.2 _ _ (Eliminate.travel_uses h _ _ t)).1

end Xinghan.Joint.Periphery
