import RimProbeWeaveTrail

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

variable {J : S → Prop} {C : Finset S}

/-- For a given permutation these two ways of measuring a cut
    are equivalent, independently of any optimality assumption. -/
theorem routesWith.bound
    (h : routesWith R z t x y u v σ T (winSites z t σ U W) U)
    (d : pairedMask R z t x y u v σ U W) :
    (winSites z t σ U W).card ≤ ((paySites z t σ).filter (splitRead U W)).card := by
  have r := siteCover.test h (Sum.elim U W) (d.base T)
  exact (Finset.card_le_card (winSites.routed z t σ U W)).trans
    ((exchange_by_card r).trans (Finset.card_le_card (winSites.debit z t σ U W)))

def routesAll (R : V → V → Prop) (z t : S → Hue) (x y u v : S)
    (σ : Hue → Hue) (T : Prop) :=
  ∀ (B : Finset S) (J : S → Prop), bids z t σ B J → routesWith R z t x y u v σ T B J

def switchBound (R : V → V → Prop) (z t : S → Hue) (x y u v : S)
    (σ : Hue → Hue) :=
  ∀ U W, pairedMask R z t x y u v σ U W →
    (winSites z t σ U W).card ≤ ((paySites z t σ).filter (splitRead U W)).card

theorem routesAll.bound (h : routesAll R z t x y u v σ T) :
    switchBound R z t x y u v σ :=
  fun U W d => routesWith.bound (h _ _ (winSites.as_bids z t σ U W)) d
end Frontier

end Xinghan.Plane
