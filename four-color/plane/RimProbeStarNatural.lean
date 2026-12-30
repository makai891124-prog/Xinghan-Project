import RimProbeStarExchange

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {π ρ : Fin 5 → Hue → Hue} {i j k : Fin 5} {Z : Fin 5 → Prop}

lemma spareFlip_avoids : ∀ a b c : Hue, a ≠ b → c ≠ a → c ≠ b →
    spareFlip a b c ≠ a ∧ spareFlip a b c ≠ b := by
  intro a b c _ r s
  have e := (spareFlip_inverse a b c).symm
  constructor
  · intro t
    rw [t] at e
    exact r (e.trans (by simp [spareFlip]))
  intro t
  rw [t] at e
  exact s (e.trans (by simp [spareFlip]))

lemma spareFlip_natural (σ : Hue ≃ Hue) (a b c : Hue) :
    spareFlip (σ a) (σ b) (σ c) = σ (spareFlip a b c) := by
  by_cases q : a = b
  · subst b
    have t : ∀ m n : Hue, spareFlip m m n = n := by decide
    rw [t,t]
  by_cases h : c = a ∨ c = b
  · have r : σ c = σ a ∨ σ c = σ b := h.imp (congrArg σ) (congrArg σ)
    rw [spareFlip,spareFlip,ite_eq_left h,ite_eq_left r]
  obtain ⟨l,m⟩ := not_or.mp h
  obtain ⟨u,v⟩ := spareFlip_avoids a b c q l m
  exact spareFlip_free _ _ _ _ (σ.injective.ne q) (σ.injective.ne l) (σ.injective.ne m)
    (σ.injective.ne u) (σ.injective.ne v) (σ.injective.ne (spareFlip_moves a b c q l m).symm)

theorem SealedDisk.exchange_names (z : SealedDisk E p T) (σ : Hue ≃ Hue) :
    Across E p T (σ ∘ lockB) (σ ∘ lockB) (edgeFlip (σ ∘ lockB)) := by
  have e := (z.five_exchange.trans (z.paint σ))
  have h : σ.symm ∘ (σ ∘ lockB) = lockB := funext fun _ => σ.symm_apply_apply _
  have u := z.paint (w₁ := σ ∘ lockB) σ.symm
  rw [h] at u
  have r := u.trans e
  have b : (fun i => (σ ∘ edgeFlip lockB i) ∘ σ.symm) = edgeFlip (σ ∘ lockB) := by
    funext i c
    simp only [edgeFlip,comp_apply,← spareFlip_natural,σ.apply_symm_apply]
  rwa [b] at r

end Frontier

end Xinghan.Plane
