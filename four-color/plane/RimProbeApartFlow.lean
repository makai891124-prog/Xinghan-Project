import RimProbeApartMin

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

lemma layerWalk.parity (h : layerWalk R z t σ B n p₀) :
    firstLayer p₀ ↔ n % 2 = 0 := by
  induction h with
  | base => exact iff_of_true trivial rfl
  | step _ e ih => cases e <;> exact ih
  | down _ _ ih =>
    have r := ih.mp trivial
    simp only [firstLayer, Sum.elim_inr, false_iff]
    omega
  | @up l _ _ _ ih =>
    have r : l % 2 ≠ 0 := fun g => ih.mpr g
    exact iff_of_true trivial (by omega)

lemma freeBound.depth (h : freeBound R z t σ) (s : B ⊆ forwardReads z t σ)
    (q : ∀ i ∈ B, ∀ m, layerWalk R z t σ B m (.inr i) → n ≤ m) :
    n * B.card ≤ (paySites z t σ).card := by
  have k (r : ℕ) (a : r ∈ Finset.range n) :
      unmet R z t σ B r = B := by
    apply Finset.filter_eq_self.mpr
    rintro i b ⟨m,c,g⟩
    exact (not_le.mpr (Finset.mem_range.mp a)) ((q i b m g).trans c)
  have b := h.unmet_sum s n
  have f : ∑ r ∈ Finset.range n, (unmet R z t σ B r).card =
      ∑ _ ∈ Finset.range n, B.card :=
    Finset.sum_congr rfl (fun r a => congrArg Finset.card (k r a))
  rw [f] at b
  simpa using b

end Frontier

end Xinghan.Plane
