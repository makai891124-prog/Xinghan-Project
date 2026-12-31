import RimProbeApartSet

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

def outFrom (R : V → V → Prop) (z : S → Hue) (σ : Hue → Hue)
    (B : Finset S) (j : S) := ∃ i ∈ B, connect (stepPaint R z σ) i j

def backInto (R : V → V → Prop) (z : S → Hue) (σ : Hue → Hue)
    (B : Finset S) (i : S) := ∃ j ∈ B, connect (stepPaint R z σ) i j

lemma outFrom.here (h : i ∈ B) : outFrom R z σ B i := ⟨i,h,connect_refl _⟩

lemma backInto.here (h : i ∈ B) : backInto R z σ B i := ⟨i,h,connect_refl _⟩

lemma outFrom.keeps (R : V → V → Prop) (z : S → Hue) (σ : Hue → Hue) (B : Finset S) :
    keepsArcs R z (σ ∘ z) (outFrom R z σ B) := by
  rintro i j ⟨v,k,h⟩ e
  exact ⟨v,k,connect_trans h (connect_of_rel e)⟩

lemma backInto.keeps (R : V → V → Prop) (z : S → Hue) (σ : Hue → Hue) (B : Finset S) :
    keepsArcs R z (σ ∘ z) (fun i => ¬ backInto R z σ B i) := by
  rintro i j h e ⟨v,k,g⟩
  exact h ⟨v,k,connect_trans (connect_of_rel e) g⟩

/-- One common position can receive in the first copy and send in the
    second. The start and end requests need not be the same. -/
def shortGates (R : V → V → Prop) (z t : S → Hue) (σ : Hue → Hue) (B : Finset S) :=
  (paySites z t σ).filter fun i => outFrom R z σ B i ∧ backInto R t σ B i

end Frontier

end Xinghan.Plane
