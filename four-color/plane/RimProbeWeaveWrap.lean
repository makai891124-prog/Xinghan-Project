import RimProbeWeaveLine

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

/-- Project a position to the original graph and read its current colour. -/
def floorSite : S ⊕ S → S := Sum.elim id id
def readsAt (z t : S → Hue) : S ⊕ S → Hue := Sum.elim z t
def firstLayer : S ⊕ S → Prop := Sum.elim (fun _ => True) (fun _ => False)

def noPass (z t : S → Hue) (x u : S) (σ : Hue → Hue) :=
  σ (z x) ≠ t u ∧ σ (t u) ≠ z x

def traceEdge (R : V → V → Prop) (z t : S → Hue) (σ : Hue → Hue) (i j : S) :=
  stepPaint R z σ i j ∨ stepPaint R t σ i j

lemma sheetArc.project (d : sheetArc R z t x y u v σ F False p₀ p₁)
    (h : noPass z t x u σ) :
    (traceEdge R z t σ (floorSite p₀) (floorSite p₁) ∧
      σ (readsAt z t p₀) = readsAt z t p₁ ∧ (firstLayer p₀ ↔ firstLayer p₁)) ∨
    (floorSite p₀ = floorSite p₁ ∧ readsAt z t p₀ = readsAt z t p₁ ∧
      (firstLayer p₀ ↔ ¬ firstLayer p₁)) := by
  cases d with
  | first e => exact .inl ⟨.inl e,e.2,Iff.rfl⟩
  | second e => exact .inl ⟨.inr e,e.2,Iff.rfl⟩
  | tie₁ k | tie₂ k | tie₃ k | tie₄ k => exact False.elim k
  | mark₁ k => exact False.elim (h.1 k)
  | mark₂ k => exact False.elim (h.2 k)
  | across k _ => exact .inr ⟨rfl,(paySites.mem.mp k).1,by simp [firstLayer]⟩
  | back k _ => exact .inr ⟨rfl,(paySites.mem.mp k).1.symm,by simp [firstLayer]⟩
end Frontier

end Xinghan.Plane
