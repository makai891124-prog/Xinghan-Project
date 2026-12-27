import ThirteenExcursionInterlace

/-! 改变起点不改变圈的顶点集。把任意两个不同的圈上点放在两段的首位。 -/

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

theorem rotated (h : peripheral G s (A ++ B)) (l : Travel G.edge z z (B ++ A)) :
    peripheral G s (B ++ A) := by
  have e : ∀ i, i ∈ nodes (B ++ A) ↔ i ∈ nodes (A ++ B) := by
    intro i
    rw [nodes_add,nodes_add,List.mem_append,List.mem_append,or_comm]
  have nd := h.simple
  rw [nodes_add] at nd
  have d := (List.perm_append_comm.nodup_iff.mp nd)
  have t := h.size
  refine ⟨⟨⟨_,l⟩,by rw [nodes_add]; exact d,by simp only [List.length_append] at *; omega,?_⟩,?_,?_⟩
  · intro i j p q g
    have w := h.full i j ((e i).mp p) ((e j).mp q) g
    simp only [meeting,List.mem_append] at w ⊢
    grind only
  · obtain ⟨i,m,n⟩ := h.outside
    exact ⟨i,m,n ∘ (e i).mp⟩
  intro i j m n p q
  exact Fixed.stay_inside (h.connected _ _ m n (p ∘ (e i).mpr) (q ∘ (e j).mpr))
    fun x k => k.ends ∘ (e x).mp

theorem rebase (h : peripheral G s D) (m : a ∈ nodes D) :
    ∃ E, peripheral G s E ∧ Travel G.edge a a E ∧
      (∀ i, i ∈ nodes E ↔ i ∈ nodes D) ∧ E.Perm D := by
  obtain ⟨x,p⟩ := h.closed
  obtain ⟨A,B,rfl,t,k,_⟩ := p.split_at m
  have g := k.join t
  exact ⟨_,rotated h g,g,fun i => (List.perm_append_comm.map Prod.fst).mem_iff,
    List.perm_append_comm⟩

end Xinghan.Joint.Excursion
