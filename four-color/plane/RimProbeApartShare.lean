import RimProbeApartOdd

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

/-- An arbitrary family of paired cuts can be counted together,
    provided each movable agreement is split at most once. -/
theorem freeBound.sum_cuts (h : freeBound R z t σ) {A : Type} (K : Finset A)
    (L M : A → S → Prop) (a : ∀ r ∈ K, keepsArcs R z (σ ∘ z) (L r))
    (b : ∀ r ∈ K, keepsArcs R t (σ ∘ t) (M r))
    (c : ∀ r ∈ K, ∀ s ∈ K, ∀ i ∈ paySites z t σ,
      splitRead (L r) (M r) i → splitRead (L s) (M s) i → r = s) :
    ∑ r ∈ K, (winSites z t σ (L r) (M r)).card ≤ (paySites z t σ).card := by
  let f := fun r => (paySites z t σ).filter (splitRead (L r) (M r))
  have q : (K : Set A).PairwiseDisjoint f := by
    intro r m s n g
    apply Finset.disjoint_left.mpr
    intro i v w
    obtain ⟨d,e⟩ := Finset.mem_filter.mp v
    exact g (c r m s n i d e (Finset.mem_filter.mp w).2)
  have u : K.biUnion f ⊆ paySites z t σ := by
    intro i d
    obtain ⟨_,_,g⟩ := Finset.mem_biUnion.mp d
    exact (Finset.mem_filter.mp g).1
  have v := Finset.card_le_card u
  rw [Finset.card_biUnion q] at v
  exact (Finset.sum_le_sum (fun r w => h _ _ (a r w) (b r w))).trans v

end Frontier

end Xinghan.Plane
