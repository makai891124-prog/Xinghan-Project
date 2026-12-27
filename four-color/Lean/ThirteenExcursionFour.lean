import ThirteenExcursionArc

/-! 四个接触点把同一条无重复的圈切成四个互不重叠的起点集合。 -/

namespace Xinghan.Joint.Excursion

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Collapse
open Xinghan.Joint.Crossing (arm)

variable {K M R : V → Prop} {m n : V}

theorem four_disjoint (h : (nodes (A ++ B ++ C ++ E)).Nodup) :
    fourParts (along A) (along B) (along C) (along E) := by
  have t := disjoint_append h
  rw [nodes_add] at h
  have f := (List.nodup_append.mp h).1
  have d := disjoint_append f
  rw [nodes_add] at f
  have e := disjoint_append (List.nodup_append.mp f).1
  simp only [disjoint,along_add] at t d
  unfold fourParts
  exact ⟨e,fun i p => d i (.inl p),fun i p => t i (.inl (.inl p)),
    fun i p => d i (.inr p),fun i p => t i (.inl (.inr p)),fun i p => t i (.inr p)⟩

theorem four_clear (m : ∀ i, S i → i ∉ nodes (A ++ B ++ C ++ E)) :
    clearOf S (along A) (along B) (along C) (along E) := by
  simp only [nodes_add,List.mem_append] at m
  apply clear_from (U := fun i => (along A i ∨ along B i) ∨ along C i ∨ along E i)
  · intro i p y
    apply m i p
    unfold along at y
    grind only
  · exact fun _ p => .inl (.inl p)
  · exact fun _ p => .inl (.inr p)
  · exact fun _ p => .inr (.inl p)
  exact fun _ p => .inr (.inr p)

end Xinghan.Joint.Excursion
