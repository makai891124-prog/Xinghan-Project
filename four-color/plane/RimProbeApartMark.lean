import RimProbeApartBest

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

/-- When the two locations are prescribed but their colours are
    free, the two layers can be optimized completely independently. -/
theorem edgeBest.raw_bound (m : Neighbours R) (p : edgeBest R z t x y u v)
    (g : Injective σ) (b : keepsArcs R z (σ ∘ z) U) (c : keepsArcs R t (σ ∘ t) W)
    (r : U x ↔ U y) (s : W u ↔ W v) :
    (winSites z t σ U W).card ≤ ((paySites z t σ).filter (splitRead U W)).card := by
  rw [←winSites.identity z t g,←paySites.identity]
  exact exchange_by_card (p.small _ _ (p.fst.switch m g b r) (p.snd.switch m g c s))

theorem edgeBest.bound_locked (m : Neighbours R) (p : edgeBest R z t x y u v)
    (g : Injective σ) (b : keepsArcs R z (σ ∘ z) U) (c : keepsArcs R t (σ ∘ t) W)
    (r : layerLock R z x y σ) (s : layerLock R t u v σ) :
    (winSites z t σ U W).card ≤ ((paySites z t σ).filter (splitRead U W)).card :=
  p.raw_bound m g b c ⟨fun h => b.path h r.1, fun h => b.path h r.2⟩
    ⟨fun h => c.path h s.1, fun h => c.path h s.2⟩

def freeBound (R : V → V → Prop) (z t : S → Hue) (σ : Hue → Hue) :=
  ∀ (U W : S → Prop), keepsArcs R z (σ ∘ z) U → keepsArcs R t (σ ∘ t) W →
    (winSites z t σ U W).card ≤ ((paySites z t σ).filter (splitRead U W)).card

theorem edgeBest.discount (m : Neighbours R) (s : CoversNames R S)
    (p : edgeBest R z t x y u v) (g : Injective σ) :
    CanUse R Quad ∨ freeBound R z t σ := by
  rcases layerLock.or_colour m s p.fst g with r|r
  · rcases layerLock.or_colour m s p.snd g with q|q
    · exact .inr fun _ _ b c => p.bound_locked m g b c r q
    exact .inl q
  exact .inl r
end Frontier

end Xinghan.Plane
