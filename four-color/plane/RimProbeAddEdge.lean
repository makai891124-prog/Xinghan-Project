import RimProbeCornerCount

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V D : Type} {G : Hypermap D} {k : D → V} {R Q : V → V → Prop} {x i j : D}

variable {n : G.node (G.node x) ≠ x} {r s : D ⊕ Bool}
variable {S : Finset V} {a b c : V}

def withEdge (R : V → V → Prop) (a b v w : V) :=
  R v w ∨ (v = a ∧ w = b) ∨ (v = b ∧ w = a)

lemma withEdge_back (h : Neighbours R) (t : a ≠ b) : Neighbours (withEdge R a b) := by
  constructor
  · rintro i j (r|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact .inl (h.back _ _ r)
    · exact .inr (.inr ⟨rfl,rfl⟩)
    · exact .inr (.inl ⟨rfl,rfl⟩)
  rintro i j (r|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact h.diff _ _ r
  · exact t
  · exact t.symm

lemma withEdge_names (h : CoversNames R S) (e : a ∈ S) (f : b ∈ S) :
    CoversNames (withEdge R a b) S := by
  rintro i j (r|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact h _ _ r
  · exact ⟨e,f⟩
  · exact ⟨f,e⟩

variable [Fintype D]

theorem add_corner (h : Drawing G k R) (n : G.node (G.node x) ≠ x) :
    Drawn (withEdge R (k (G.edge x)) (k (G.node x))) := by
  apply use_drawing (G:=cornerMap n) (k:=k ∘ cornerBack G x)
  refine ⟨corner_planar n h.planar,?_,corner_region h n,?_⟩
  · rintro (v|b)
    · exact congrArg Sum.inl (h.flip v)
    cases b <;> rfl
  rintro a b (r|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · obtain ⟨i,e,t⟩ := h.edge _ _ r
    exact ⟨.inl i,e,t⟩
  · exact ⟨.inr true,drawing_face h (G.edge x),rfl⟩
  exact ⟨.inr false,rfl,drawing_face h (G.edge x)⟩

lemma corner_clean (z : CriticalNet R S) (h : Drawing G k R) (m : Economical G R)
    (x : D) : k (G.edge x) ≠ k (G.node x) ∧ G.node (G.node x) ≠ x := by
  have a := (return_label h x).trans (congrArg k (h.flip x)).symm
  have t : k (G.edge x) ≠ k (G.node x) := by
    intro e
    have v := no_parallel z.simple h m e.symm a
    have r := G.nodeK x
    rw [v,h.flip] at r
    exact no_isolated_face z.simple h m z.names
      (fun i k => lt_of_lt_of_le (by decide : 1 < 4) (at_least_four z k)) x r
  refine ⟨t,?_⟩
  intro e
  have b := return_label h (G.node x)
  rw [e] at b
  exact t b

end Frontier

end Xinghan.Plane
