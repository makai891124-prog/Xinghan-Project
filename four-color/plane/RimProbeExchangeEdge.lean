import RimProbeHookChord

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical
variable {V D : Type} {G : Hypermap D} {k : D → V} {R L : V → V → Prop}
variable {x a b c v w : V} {S : Finset V}

lemma withEdge_comm (R : V → V → Prop) (a b : V) :
    withEdge R a b = withEdge R b a := by
  funext v w
  exact propext (or_congr Iff.rfl or_comm)

/-- In a maximal minimal counterexample the two common neighbours
    locate the opposite diagonal, without a chosen embedding as input. -/
theorem MaximalNet.exchange (z : MaximalNet R S) (e : R x a)
    (q : bothNear R x a v) (t : bothNear R x a w) (r : v ≠ w) :
    Drawn (withEdge (unhook R x a) v w) := by
  obtain ⟨D,ft,G,k,h,m⟩ := cheapest z.drawn
  obtain ⟨i,rfl,rfl⟩ := h.edge _ _ e
  let j := G.edge (G.node i)
  have l : G.face j = i := G.nodeK _
  have f : k (G.face i) = k i := drawing_face h i
  have p : k j = k i := return_label h _
  have b := all_live z.simple h m (G.face i)
  have c := all_live z.simple h m j
  rw [f] at b
  rw [p] at c
  have y := z.consecutive h m j
  rw [l] at y
  have u := z.consecutive h m i
  have diff : k (G.edge (G.face i)) ≠ k (G.edge j) := by
    intro eq
    have d := no_parallel z.simple h m (f.trans p.symm) eq
    exact no_double_face z.toCriticalNet h i (z.names _ _ b).1
      ((congrArg G.face d).trans l)
  have hj : j ≠ i := fun t => z.simple.diff _ _ y (congrArg (k ∘ G.edge) t)
  have hi : G.face i ≠ i := fun t => z.simple.diff _ _ u (congrArg (k ∘ G.edge) t.symm)
  have H := hook_chord h i j l hj hi
    (fun t => z.simple.diff _ _ c (congrArg k t.symm))
    (fun t => z.simple.diff _ _ b (congrArg k t.symm)) diff
  rcases resolve_mutual z.toCriticalNet e q t r ⟨b,u⟩ with A|A <;>
    rcases resolve_mutual z.toCriticalNet e q t r ⟨c,z.simple.back _ _ y⟩ with B|B
  · exact (diff (A.trans B.symm)).elim
  · rwa [A,B] at H
  · rwa [A,B,withEdge_comm] at H
  exact (diff (A.trans B.symm)).elim

end Frontier

end Xinghan.Plane
