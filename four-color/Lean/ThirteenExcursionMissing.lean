import ThirteenExcursionCross

/-! 两个相交的圈若不能沿交集从一点到另一点，第二个圈必须给出一段离开第一个圈的路径。 -/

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

theorem route_walk (p : Travel G.edge a b A) (h : ∀ i ∈ nodes A, K i) (k : K b) :
    Walk G.edge K a b := by
  induction p with
  | here => exact .start k
  | @next i j u D e m ih =>
    have l := ih (fun _ w => h _ (List.mem_cons_of_mem _ w)) k
    exact ((Walk.start (h i List.mem_cons_self)).step (.inl e) l.begins).append l

theorem same_circle (h : circuit G D) (m : a ∈ nodes D) (n : b ∈ nodes D) :
    Walk G.edge (along D) a b := by
  obtain ⟨x,g⟩ := h.closed
  obtain ⟨A,B,rfl,p,q,_⟩ := g.split_at m
  rw [nodes_add,List.mem_append] at n
  obtain ⟨E,F,l,u,_,_⟩ := (q.join p).split_at (d := b)
    (show b ∈ nodes (B ++ A) by rw [nodes_add,List.mem_append]; exact n.symm)
  refine route_walk u ?_ (along_add.mpr n)
  intro i t
  have f : along (B ++ A) i := by rw [l]; exact along_add.mpr (.inl t)
  exact along_add.mpr (along_add.mp f).symm

def common (D : List (Edge V)) (K : V → Prop) (i : V) := along D i ∧ K i

theorem route_missing (p : Travel G.edge a b A)
    (m : ∀ i ∈ nodes A, along D i) (h : common D K b)
    (k : ¬Walk G.edge (common D K) a b) : ∃ i, i ∈ nodes A ∧ ¬K i := by
  apply Classical.byContradiction
  intro n
  exact k (route_walk p (fun i l => ⟨m _ l,Classical.byContradiction fun f => n ⟨i,l,f⟩⟩) h)

end Xinghan.Joint.Excursion
