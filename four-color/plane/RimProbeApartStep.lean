import RimProbeApartFlow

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

variable {m n : ℕ}

/-- A short route need not come back to its own starting site. -/
theorem freeBound.budget (h : freeBound R z t σ) (s : B ⊆ forwardReads z t σ)
    (q : (paySites z t σ).card < n * B.card) :
    ∃ i ∈ B, ∃ k, 2*k+1 < n ∧ layerWalk R z t σ B (2*k+1) (.inr i) := by
  by_contra l
  apply (not_le.mpr q) (h.depth s ?_)
  intro i r a k
  by_contra g
  have j : a % 2 ≠ 0 := fun e => k.parity.mpr e
  have v : 2 * (a / 2) + 1 = a := by omega
  exact l ⟨i,r,a / 2,by omega,by rw [v];exact k⟩

theorem edgeBest.budget (a : Neighbours R) (r : CoversNames R S)
    (p : edgeBest R z t x y u v) (g : Injective σ)
    (s : B ⊆ forwardReads z t σ) (q : (paySites z t σ).card < n * B.card) :
    CanUse R Quad ∨ ∃ i ∈ B, ∃ k, 2*k+1 < n ∧ layerWalk R z t σ B (2*k+1) (.inr i) :=
  (p.discount a r g).imp_right (fun h => h.budget s q)

end Frontier

end Xinghan.Plane
