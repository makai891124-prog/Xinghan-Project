import RimProbeApartLock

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

lemma two_name_map {a b c d : Hue} (h : a ≠ b) (k : c ≠ d) :
    ∃ σ : Hue → Hue, Injective σ ∧ σ a = c ∧ σ b = d := by
  let ρ := Equiv.swap a c
  let τ := Equiv.swap (ρ b) d
  have m : ρ a = c := Equiv.swap_apply_left _ _
  have u : c ≠ ρ b := fun g => h (ρ.injective (m.trans g))
  refine ⟨τ ∘ ρ,τ.injective.comp ρ.injective,?_,Equiv.swap_apply_left _ _⟩
  rw [Function.comp_apply,m]
  exact Equiv.swap_apply_of_ne_of_ne u k

theorem loopAtAll.arbitrary (k : loopAtAll R i) (m : Neighbours R)
    (a : edgeLegal (arcPorts R S) z) (b : edgeLegal (arcPorts R S) t)
    {c d : Hue} (l : z i ≠ c) (r : t i ≠ d) :
    ∃ σ : Hue → Hue, Injective σ ∧ σ (t i) = c ∧ σ d = z i ∧
      ∃ j w : S, R i j ∧ R i w ∧ z j = c ∧ t w = d ∧
        connect (offPoint (forceArc R z (σ ∘ t)) i) j w := by
  obtain ⟨σ,p,q,h⟩ := two_name_map r l.symm
  exact ⟨σ,p,q,h,k.directions m a b p q h l⟩

end Frontier

end Xinghan.Plane
