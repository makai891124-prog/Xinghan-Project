import RimProbeApartRead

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

/-- If 3|B| outgrows the number of movable agreements, some requests
    must have a common gate for their top and bottom routes. -/
theorem freeBound.three (h : freeBound R z t σ) (s : B ⊆ forwardReads z t σ) :
    3 * B.card ≤ (paySites z t σ).card + 2 * (shortGates R z t σ B).card := by
  unfold shortGates
  rw [← gate_cuts]
  have a := outFrom.keeps R z σ B
  have b := backInto.keeps R t σ B
  have c : ∀ i ∈ B, outFrom R z σ B i := fun _ p => outFrom.here p
  have d : ∀ i ∈ B, backInto R t σ B i := fun _ p => backInto.here p
  obtain ⟨e,f⟩ := h.ends s a b c d
  have g := h.region s a b c d
  omega

theorem freeBound.direct (h : freeBound R z t σ) (s : B ⊆ forwardReads z t σ)
    (n : (paySites z t σ).card < 3 * B.card) :
    ∃ i ∈ B, ∃ j ∈ B, ∃ w ∈ paySites z t σ, connect (stepPaint R z σ) i w ∧
      connect (stepPaint R t σ) w j := by
  have r := h.three s
  have k : 0 < (shortGates R z t σ B).card := by omega
  obtain ⟨w,b⟩ := Finset.card_pos.mp k
  obtain ⟨d,⟨i,a,c⟩,j,f,g⟩ := Finset.mem_filter.mp b
  exact ⟨i,a,j,f,w,d,c,g⟩

end Frontier

end Xinghan.Plane
