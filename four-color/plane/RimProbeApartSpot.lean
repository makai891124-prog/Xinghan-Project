import RimProbeApartStep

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

variable {T : Prop} {P : S ⊕ S → Prop} {p₀ p₁ : S ⊕ S}

variable {C : Finset S}

variable {r : Fin 5 → S} {a₀ : Hue}

theorem copyOn.valid (m : Neighbours R)
    (b : edgeLegal (arcPorts R S) z) (c : edgeLegal (arcPorts R S) t)
    (q : keepsArcs R z t U) : edgeLegal (arcPorts R S) (copyOn z t U) := by
  apply (arcPorts.proper m).mpr
  intro i j e d
  by_cases g : U i
  · rw [copyOn.in_set g] at d
    by_cases h : U j
    · rw [copyOn.in_set h] at d
      exact (arcPorts.proper m).mp c _ _ e d
    rw [copyOn.out_set h] at d
    exact h (q _ _ g ⟨e,d⟩)
  rw [copyOn.out_set g] at d
  by_cases h : U j
  · rw [copyOn.in_set h] at d
    exact g (q _ _ h ⟨m.back _ _ e,d.symm⟩)
  rw [copyOn.out_set h] at d
  exact (arcPorts.proper m).mp b _ _ e d

lemma recolour_legal (m : Neighbours R) (b : edgeLegal (arcPorts R S) z)
    (g : Injective σ) : edgeLegal (arcPorts R S) (σ ∘ z) :=
  (arcPorts.proper m).mpr fun i j e => fun d => (arcPorts.proper m).mp b i j e (g d)

def rimRoute (R : V → V → Prop) (z t : S → Hue) (r : Fin 5 → S) (a : Hue) :=
  ∃ i j, z (r i) = a ∧ t (r j) = a ∧ connect (forceArc R z t) (r i) (r j)

end Frontier

end Xinghan.Plane
