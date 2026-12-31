import RimProbeApartPath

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

lemma freeBound.region (h : freeBound R z t σ) (s : B ⊆ forwardReads z t σ)
    (k : keepsArcs R z (σ ∘ z) U) (l : keepsArcs R t (σ ∘ t) (fun i => ¬ W i))
    (a : ∀ i ∈ B, U i) (b : ∀ i ∈ B, W i) :
    B.card ≤ ((paySites z t σ).filter fun i => U i ↔ W i).card := by
  have r : B ⊆ winSites z t σ U (fun i => ¬ W i) := by
    intro i e
    obtain ⟨d,f⟩ := forwardReads.mem.mp (s e)
    exact winSites.mem.mpr ⟨d,.inl ⟨a i e,not_not.mpr (b i e),f⟩⟩
  refine (Finset.card_le_card r).trans ((h _ _ k l).trans (Finset.card_le_card ?_))
  intro i e
  obtain ⟨d,f⟩ := Finset.mem_filter.mp e
  apply Finset.mem_filter.mpr
  refine ⟨d,?_⟩
  unfold splitRead at f
  tauto

theorem freeBound.ends (h : freeBound R z t σ) (s : B ⊆ forwardReads z t σ)
    (k : keepsArcs R z (σ ∘ z) U) (l : keepsArcs R t (σ ∘ t) (fun i => ¬ W i))
    (a : ∀ i ∈ B, U i) (b : ∀ i ∈ B, W i) :
    B.card ≤ ((paySites z t σ).filter U).card ∧
    B.card ≤ ((paySites z t σ).filter W).card := by
  have c := h.region (W:=fun _ => True) s k (fun _ _ p _ => p) a (fun _ _ => trivial)
  have d := h.region (U:=fun _ => True) s (fun _ _ _ _ => trivial) l (fun _ _ => trivial) b
  exact ⟨by simpa using c,by simpa using d⟩

end Frontier

end Xinghan.Plane
