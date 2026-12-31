import RimProbeRiseCount

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}

/-- Splicing two records with the same anchored fault preserves that fault. -/
theorem soloPaint.join (m : Neighbours R) (b : soloPaint R t u v)
    (c : soloPaint R l u v) (q : keepsArcs R t l U)
    (r : U u → l u = t u) (s : U v → l v = t v) :
    soloPaint R (copyOn t l U) u v ∧ copyOn t l U u = t u := by
  have eq : copyOn t l U u = t u := by
    by_cases k : U u
    · exact (copyOn.in_set k _ _).trans (r k)
    exact copyOn.out_set k _ _
  have eq₂ : copyOn t l U v = t v := by
    by_cases k : U v
    · exact (copyOn.in_set k _ _).trans (s k)
    exact copyOn.out_set k _ _
  refine ⟨⟨b.link,eq.trans (b.equal.trans eq₂.symm),?_⟩,eq⟩
  intro i j a h
  by_cases g : U i
  · rw [copyOn.in_set g] at h
    by_cases k : U j
    · rw [copyOn.in_set k] at h
      exact c.all _ _ a h
    rw [copyOn.out_set k] at h
    exact False.elim (k (q i j g ⟨a,h⟩))
  rw [copyOn.out_set g] at h
  by_cases k : U j
  · rw [copyOn.in_set k] at h
    exact False.elim (g (q j i k ⟨m.back _ _ a,h.symm⟩))
  rw [copyOn.out_set k] at h
  exact b.all _ _ a h

end Frontier

end Xinghan.Plane
