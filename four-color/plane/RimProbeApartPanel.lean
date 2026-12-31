import RimProbeApartShare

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

/-- Number of changes of copy, starting from one of the top requests.
    Horizontal steps are free. The same spatial site may occur twice. -/
inductive layerWalk (R : V → V → Prop) (z t : S → Hue) (σ : Hue → Hue)
    (B : Finset S) : ℕ → S ⊕ S → Prop where
  | base {i : S} : i ∈ B → layerWalk R z t σ B 0 (.inl i)
  | step {n : ℕ} {p q : S ⊕ S} : layerWalk R z t σ B n p →
      plainArc R z t σ p q → layerWalk R z t σ B n q
  | down {n : ℕ} {i : S} : layerWalk R z t σ B n (.inl i) →
      i ∈ paySites z t σ → layerWalk R z t σ B (n+1) (.inr i)
  | up {n : ℕ} {i : S} : layerWalk R z t σ B n (.inr i) →
      i ∈ paySites z t σ → layerWalk R z t σ B (n+1) (.inl i)

def byLayer (R : V → V → Prop) (z t : S → Hue) (σ : Hue → Hue)
    (B : Finset S) (n : ℕ) (p : S ⊕ S) :=
  ∃ k ≤ n, layerWalk R z t σ B k p

lemma byLayer.step {n : ℕ} (h : byLayer R z t σ B n p₀) (e : plainArc R z t σ p₀ p₁) :
    byLayer R z t σ B n p₁ := by
  obtain ⟨d,b,c⟩ := h
  exact ⟨d,b,.step c e⟩

end Frontier

end Xinghan.Plane
