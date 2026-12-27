import ThirteenPeripheryLeg

/-! 从第一接触点出发，另两点总有一个先到。各段允许任意长。 -/

namespace Xinghan.Joint.Periphery

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

def parts (G : Graph V) (D : List (Edge V)) (a b c : V) :=
  ∃ E F L, D = E ++ F ++ L ∧ Travel G.edge a b E ∧ Travel G.edge b c F ∧ Travel G.edge c a L

theorem order_three (h : Travel G.edge a a D) (m : b ∈ nodes D) (n : c ∈ nodes D) :
    parts G D a b c ∨ parts G D a c b := by
  obtain ⟨E,F,rfl,w,g,_⟩ := h.split_at m
  rw [nodes_add,List.mem_append] at n
  rcases n with l|l
  · obtain ⟨L,T,rfl,x,y,_⟩ := w.split_at l
    exact .inr ⟨_,_,_,rfl,x,y,g⟩
  obtain ⟨L,T,rfl,x,y,_⟩ := g.split_at l
  exact .inl ⟨_,_,_,(List.append_assoc _ _ _).symm,w,x,y⟩

theorem separate (nd : (nodes (E ++ F ++ L)).Nodup)
    (t : Travel G.edge a b E) (u : Travel G.edge b c F) (v : Travel G.edge c a L)
    (m : a ≠ b) (n : b ≠ c) (r : a ≠ c) :
    c ∉ nodes E ∧ a ∉ nodes F ∧ b ∉ nodes L := by
  have z := starts t (List.ne_nil_of_length_pos (length_ne t m))
  have y := starts u (List.ne_nil_of_length_pos (length_ne u n))
  have x := starts v (List.ne_nil_of_length_pos (length_ne v r.symm))
  rw [nodes_add,nodes_add] at nd
  obtain ⟨d,_,e⟩ := List.nodup_append.mp nd
  have h := (List.nodup_append.mp d).2.2
  exact ⟨fun k => e _ (List.mem_append_left _ k) _ x rfl,fun k => h _ z _ k rfl,
    fun k => e _ (List.mem_append_right _ y) _ k rfl⟩

end Xinghan.Joint.Periphery
