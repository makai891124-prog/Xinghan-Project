import RimProbeWeaveChanged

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

/-- Away from a chosen exception set F, a moving agreement
    must be flipped in both layers or in neither. -/
def syncAway (z t : S → Hue) (σ : Hue → Hue) (F : Finset S) (U W : S → Prop) :=
  ∀ i ∈ paySites z t σ, i ∉ F → (U i ↔ W i)

theorem closestSolo.cut_bound (m : Neighbours R) (p : closestSolo R z t x y u v)
    (a : z x ≠ t u) (g : Injective σ) (h : pairedMask R z t x y u v σ U W)
    (s : syncAway z t σ F U W) : (winSites z t σ U W).card ≤ F.card := by
  apply (p.charge m a g h).trans
  apply Finset.card_le_card
  intro i q
  obtain ⟨b,c⟩ := Finset.mem_filter.mp q
  exact by_contra (fun n => c (s i b n))

theorem closestSolo.synchronize (m : Neighbours R) (p : closestSolo R z t x y u v)
    (a : z x ≠ t u) (g : Injective σ) (h : pairedMask R z t x y u v σ U W)
    (s : syncAway z t σ ∅ U W) (f : z i ≠ t i) (w : σ (z i) = t i) (b : U i) : W i := by
  by_contra c
  have d := p.cut_bound m a g h s
  have e := Finset.card_pos.mpr
    (show (winSites z t σ U W).Nonempty from ⟨i,winSites.mem.mpr ⟨f,.inl ⟨b,c,w⟩⟩⟩)
  rw [Finset.card_empty] at d
  omega
end Frontier

end Xinghan.Plane
