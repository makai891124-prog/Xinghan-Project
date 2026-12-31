import RimProbeWeaveMap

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

theorem switchBound.routes (b : soloPaint R z x y) (c : soloPaint R t u v)
    (g : Injective σ) (q : T ∨ CriticalNet R S)
    (w : switchBound R z t x y u v σ) : routesAll R z t x y u v σ T := by
  intro B J d
  apply siteTest.cover
  intro P r
  have h := w _ _ (sheetArc.mask b c g q r)
  exact card_by_exchange ((Finset.card_le_card (d.wins P)).trans
    (h.trans (Finset.card_le_card (splitRead.pays _ B J P))))

theorem routesAll.iff (b : soloPaint R z x y) (c : soloPaint R t u v)
    (g : Injective σ) (q : T ∨ CriticalNet R S) :
    routesAll R z t x y u v σ T ↔ switchBound R z t x y u v σ :=
  ⟨bound,switchBound.routes b c g q⟩

theorem closestSolo.all_routes (m : Neighbours R) (p : closestSolo R z t x y u v)
    (a : z x ≠ t u) (g : Injective σ) (q : T ∨ CriticalNet R S) :
    routesAll R z t x y u v σ T := fun _ _ b => p.routes m a g q b
end Frontier

end Xinghan.Plane
