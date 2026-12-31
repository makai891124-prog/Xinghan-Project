import RimProbeApartMove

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

def unmet (R : V → V → Prop) (z t : S → Hue) (σ : Hue → Hue)
    (B : Finset S) (n : ℕ) := B.filter fun i => ¬ byLayer R z t σ B n (.inr i)

/-- Add the counts of requests still unserved after 0, 1, ... changes of copy.
    Each movable agreement can be charged to at most one level. -/
theorem freeBound.unmet_sum (h : freeBound R z t σ) (s : B ⊆ forwardReads z t σ)
    (n : ℕ) :
    ∑ r ∈ Finset.range n, (unmet R z t σ B r).card ≤ (paySites z t σ).card := by
  let L := fun (r : ℕ) (i : S) => byLayer R z t σ B r (.inl i)
  let M := fun (r : ℕ) (i : S) => byLayer R z t σ B r (.inr i)
  have k := h.sum_cuts (Finset.range n) L M
    (fun _ _ _ _ b c => byLayer.step b (.first c))
    (fun _ _ _ _ b c => byLayer.step b (.second c))
    (fun _ _ _ _ _ e => byLayer.once e)
  refine le_trans (Finset.sum_le_sum ?_) k
  intro r _
  apply Finset.card_le_card
  intro i d
  obtain ⟨a,b⟩ := Finset.mem_filter.mp d
  obtain ⟨v,w⟩ := forwardReads.mem.mp (s a)
  exact winSites.mem.mpr ⟨v,.inl ⟨⟨0,Nat.zero_le _,.base a⟩,b,w⟩⟩

end Frontier

end Xinghan.Plane
