import RimProbeDartTurn

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical
variable {V D : Type} {G : Hypermap D} {k : D → V} {R Q : V → V → Prop} {x i j : D}
variable {n : G.node (G.node x) ≠ x} {r s : D ⊕ Bool}
variable {S U : Finset V} {a b c d : V}

variable [Fintype D]

lemma MaximalNet.node_back (z : MaximalNet R S) (h : Drawing G k R)
    (m : Economical G R) (x : D) :
    k (G.node (G.node x)) = k (G.edge x) := by
  by_contra bad
  have n := (corner_clean z.toCriticalNet h m x).2
  let g := cornerMap n
  let l := k ∘ cornerBack G x
  let r : D ⊕ Bool := .inr false
  have f : l (g.edge r) = k (G.edge x) := drawing_face h _
  have w : l (g.node r) = k (G.node (G.node x)) := rfl
  have e : l (g.edge r) ≠ l (g.node r) := by rw [f,w];exact Ne.symm bad
  have q := corner_step (corner_repeat h n) r e
  change Drawn (withEdge R (l (g.edge r)) (l (g.node r))) at q
  rw [f,w] at q
  have p := z.closed _ (label_in_set z.simple h m z.names (G.edge x)) _
    (label_in_set z.simple h m z.names (G.node (G.node x))) (Ne.symm bad) q
  have c := all_live z.simple h m (G.node x)
  have d := all_live z.simple h m (G.node (G.node x))
  have a := z.corner h m (G.node x)
  rw [return_label h] at c a d
  exact z.no_four (all_live z.simple h m x) (z.simple.back _ _ c) a
    (z.corner h m x) p (z.simple.back _ _ d)

theorem MaximalNet.node_three (z : MaximalNet R S) (h : Drawing G k R)
    (m : Economical G R) (x : D) : G.node (G.node (G.node x)) = x := by
  apply no_parallel z.simple h m
  · exact (z.node_back h m _).trans (return_label h x)
  exact (return_label h _).trans (z.node_back h m x)

end Frontier

end Xinghan.Plane
