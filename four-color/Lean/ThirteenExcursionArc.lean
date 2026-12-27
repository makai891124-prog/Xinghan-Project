import ThirteenExcursionBridge

/-! 路径段取所有边的起点。只要路径非空，这些点相连，且能接到该段的末点。 -/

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

def along (D : List (Edge V)) (i : V) := i ∈ nodes D

theorem segment (p : Travel G.edge a b D) (m : D ≠ []) :
    rooted G (along D) a ∧ port G (along D) b := by
  induction p with
  | here => contradiction
  | @next i j k D e p ih =>
    by_cases g : D = []
    · subst D
      cases p
      have f : along [(i,j)] i := List.mem_cons_self
      refine ⟨⟨f,?_⟩,i,f,e⟩
      intro x h
      have t : x = i := List.mem_singleton.mp h
      subst x
      exact .start f
    obtain ⟨⟨t,w⟩,u,z,r⟩ := ih g
    have sub (x : V) (h : along D x) : along ((i,j)::D) x := List.mem_cons_of_mem _ h
    have l := (Walk.start (E := G.edge) (ok := along ((i,j)::D)) (x := i) List.mem_cons_self)
    refine ⟨⟨List.mem_cons_self,?_⟩,u,sub _ z,r⟩
    intro x h
    rcases List.mem_cons.mp h with q|q
    · exact q.symm ▸ l
    exact (l.step (.inl e) (sub _ t)).append (Fixed.stay_inside (w x q) fun _ p => sub _ p.ends)

theorem along_add : along (A ++ B) x ↔ along A x ∨ along B x := by
  rw [along,nodes_add,List.mem_append]
  rfl

theorem disjoint_append (m : (nodes (A ++ B)).Nodup) : disjoint (along A) (along B) := by
  rw [nodes_add] at m
  exact fun i h k => (List.nodup_append.mp m).2.2 i h i k rfl

end Xinghan.Joint.Excursion
