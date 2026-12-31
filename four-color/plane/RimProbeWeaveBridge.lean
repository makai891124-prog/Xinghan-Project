import RimProbeWeaveUnion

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

def jointPanel (z t : S → Hue) (I : Finset Hue) : Finset S :=
  Finset.univ.filter (fun i => z i ∈ I ∧ t i ∈ I)

lemma jointPanel.mem : i ∈ jointPanel z t I ↔ z i ∈ I ∧ t i ∈ I := by
  simp [jointPanel]

def splitCost (z t : S → Hue) (I : Finset Hue) (f g : S → Hue) : Finset S :=
  jointPanel z t I ∩ edits f g

lemma splitCost.mem : i ∈ splitCost z t I f g ↔ (z i ∈ I ∧ t i ∈ I) ∧ f i ≠ g i := by
  rw [splitCost,Finset.mem_inter,jointPanel.mem,edits.mem]

theorem panelFill.off (k : panelFill R z I f) (l : panelFill R t I g)
    (h : i ∉ jointPanel z t I) :
    (refillPanel z I f i = refillPanel t I g i ↔ z i = t i) := by
  rw [jointPanel.mem] at h
  by_cases d : z i = t i
  · have c : z i ∉ I := fun r => h ⟨r,d ▸ r⟩
    have b : t i ∉ I := by rwa [←d]
    rw [refillPanel.outside b,refillPanel.outside c]
  have a : z i ∉ I ∨ t i ∉ I := by tauto
  exact iff_of_false (k.distinct l d a) d

theorem panelFill.edits_on (z t f g : S → Hue) (I : Finset Hue) :
    jointPanel z t I ∩ edits (refillPanel z I f) (refillPanel t I g) =
      splitCost z t I f g := by
  ext i
  rw [Finset.mem_inter,jointPanel.mem,edits.mem,splitCost.mem]
  by_cases d : z i ∈ I ∧ t i ∈ I
  · rw [refillPanel.inside d.1,refillPanel.inside d.2]
  simp [d]
end Frontier

end Xinghan.Plane
