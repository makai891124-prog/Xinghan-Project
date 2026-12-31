import RimProbeApartStart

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

def rimAlone (r : Fin 5 → S) (z : S → Hue) (i : Fin 5) :=
  ∀ j, z (r j) = z (r i) → j = i

lemma rimRoute.alone {i j : Fin 5}
    (h : rimRoute R z (σ ∘ t) r (z (r i))) (a : rimAlone r z i)
    (b : rimAlone r t j) (g : Injective σ) (e : σ (t (r j)) = z (r i)) :
    connect (forceArc R z (σ ∘ t)) (r i) (r j) := by
  obtain ⟨u,v,k,l,p⟩ := h
  rw [a _ k,b _ (g (l.trans e.symm))] at p
  exact p

lemma rimRoute.same {i j : Fin 5}
    (h : rimRoute R z (σ ∘ z) r (z (r i))) (a : rimAlone r z i)
    (b : rimAlone r z j) (g : Injective σ) (e : σ (z (r j)) = z (r i)) :
    connect (stepPaint R z σ) (r i) (r j) :=
  h.alone a b g e

/-- A permutation sending the target label to the source label
    requires a path in the forward direction from source to target. -/
def rimLocked (R : V → V → Prop) (r : Fin 5 → S) (z : S → Hue) :=
  ∀ (σ : Hue → Hue), Injective σ → ∀ a, rimRoute R z (σ ∘ z) r a

end Frontier

end Xinghan.Plane
