import RimProbeWeaveLock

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

variable {d₁ d₂ : S → Hue} {W : S → Prop} {F H B : Finset S}

lemma keepsArcs.switch_ne (m : Neighbours R) (g : Injective σ)
    (h : keepsArcs R z (σ ∘ z) U) (q : R i j)
    (t : recolourOn z σ U i = recolourOn z σ U j) : z i = z j := by
  by_cases b : U i
  · rw [recolourOn.in_set b] at t
    by_cases c : U j
    · rw [recolourOn.in_set c] at t
      exact g t
    rw [recolourOn.out_set c] at t
    exact False.elim (c (h i j b ⟨q,t⟩))
  rw [recolourOn.out_set b] at t
  by_cases c : U j
  · rw [recolourOn.in_set c] at t
    exact False.elim (b (h j i c ⟨m.back _ _ q,t.symm⟩))
  rw [recolourOn.out_set c] at t
  exact t

theorem soloPaint.switch (m : Neighbours R) (p : soloPaint R z x y)
    (g : Injective σ) (h : keepsArcs R z (σ ∘ z) U) (q : U x ↔ U y) :
    soloPaint R (recolourOn z σ U) x y := by
  refine ⟨p.link,?_,fun i j r s => p.all _ _ r (h.switch_ne m g r s)⟩
  by_cases b : U x
  · rw [recolourOn.in_set b,recolourOn.in_set (q.mp b),p.equal]
  rw [recolourOn.out_set b,recolourOn.out_set (mt q.mpr b),p.equal]
end Frontier

end Xinghan.Plane
