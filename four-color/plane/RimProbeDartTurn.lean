import RimProbeDartClique

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical
variable {V D : Type} {G : Hypermap D} {k : D → V} {R Q : V → V → Prop} {x i j : D}
variable {n : G.node (G.node x) ≠ x} {r s : D ⊕ Bool}
variable {S U : Finset V} {a b c d : V}

theorem MaximalNet.no_four (z : MaximalNet R S)
    (ab : R a b) (ac : R a c) (ad : R a d)
    (bc : R b c) (bd : R b d) (cd : R c d) : False := by
  have f := z.simple.diff _ _ bc
  have g := z.simple.diff _ _ bd
  have h := z.simple.diff _ _ cd
  apply z.no_three_friends (U:={b,c,d}) (a:=a) (by simp [f,g,h])
  · intro i m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact ab
    · exact ac
    exact ad
  intro i m j n t
  simp only [Finset.mem_insert,Finset.mem_singleton] at m n
  rcases m with rfl|rfl|rfl <;> rcases n with rfl|rfl|rfl
  · exact (t rfl).elim
  · exact bc
  · exact bd
  · exact z.simple.back _ _ bc
  · exact (t rfl).elim
  · exact cd
  · exact z.simple.back _ _ bd
  · exact z.simple.back _ _ cd
  exact (t rfl).elim

variable [Fintype D]

lemma corner_repeat (h : Drawing G k R) (n : G.node (G.node x) ≠ x) :
    Drawing (cornerMap n) (k ∘ cornerBack G x) R := by
  refine ⟨corner_planar n h.planar,?_,corner_region h n,?_⟩
  · rintro (v|b)
    · exact congrArg Sum.inl (h.flip v)
    cases b <;> rfl
  intro a b c
  obtain ⟨i,e,t⟩ := h.edge _ _ c
  exact ⟨.inl i,e,t⟩

lemma corner_step (h : Drawing G k R) (x : D)
    (d : k (G.edge x) ≠ k (G.node x)) : Drawn (withEdge R (k (G.edge x)) (k (G.node x))) := by
  apply add_corner h
  intro a
  have y := return_label h (G.node x)
  rw [a] at y
  exact d y

end Frontier

end Xinghan.Plane
