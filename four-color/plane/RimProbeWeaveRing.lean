import RimProbeWeavePath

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

variable {I : Finset Hue} {f g : S → Hue}

def panelOnly (z t : S → Hue) (I : Finset Hue) (i : S) :=
  z i ∈ I ∧ t i ∉ I

def touchesBoth (R : V → V → Prop) (z t : S → Hue) (I : Finset Hue) (F : Finset S) :=
  (∃ i ∈ F, ∃ j : S, R i j ∧ panelOnly z t I j) ∧
  (∃ i ∈ F, ∃ j : S, R i j ∧ panelOnly t z I j)

/-- The components are measured in the subgraph induced on the
    split sites, using only the original spatial adjacency. -/
def shutIn (R : V → V → Prop) (F H : Finset S) :=
  F.Nonempty ∧ F ⊆ H ∧ ∀ i ∈ F, ∀ j ∈ H, R i j → j ∈ F

lemma panelFill.member (k : panelFill R z I f) :
    refillPanel z I f i ∈ I ↔ z i ∈ I := by
  by_cases d : z i ∈ I
  · rw [refillPanel.inside d]
    exact iff_of_true (k.inside _ d) d
  rw [refillPanel.outside d]

lemma splitCost.boundary
    (q : shutIn R F (splitCost z t I f g)) (e : i ∈ F) (r : R i j)
    (h : j ∈ edits (refillPanel z I f) (refillPanel t I g)) (d : j ∉ F) :
    j ∉ jointPanel z t I := by
  intro v
  have b := Finset.mem_inter.mpr ⟨v,h⟩
  rw [panelFill.edits_on] at b
  exact d (q.2.2 i e j b r)
end Frontier

end Xinghan.Plane
