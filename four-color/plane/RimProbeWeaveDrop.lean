import RimProbeWeaveGraph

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

theorem sheetArc.drop_one (b : layerLock R z x y σ) (c : layerLock R t u v σ)
    (d : sheetArc R z t x y u v σ F T p₀ p₁) :
    connect (sheetArc R z t x y u v σ F False) p₀ p₁ := by
  cases d with
  | first h => exact connect_of_rel (.first h)
  | second h => exact connect_of_rel (.second h)
  | tie₁ => exact lift_left b.1
  | tie₂ => exact lift_left b.2
  | tie₃ => exact lift_right c.1
  | tie₄ => exact lift_right c.2
  | mark₁ h => exact connect_of_rel (.mark₁ h)
  | mark₂ h => exact connect_of_rel (.mark₂ h)
  | across h q => exact connect_of_rel (.across h q)
  | back h q => exact connect_of_rel (.back h q)

theorem sheetArc.drop_ties (b : layerLock R z x y σ) (c : layerLock R t u v σ)
    (d : connect (sheetArc R z t x y u v σ F T) p₀ p₁) :
    connect (sheetArc R z t x y u v σ F False) p₀ p₁ := by
  induction d with
  | refl => exact connect_refl _
  | tail _ e r => exact connect_trans r (drop_one b c e)

variable {J : S → Prop}

theorem routesWith.drop_ties (b : layerLock R z x y σ) (c : layerLock R t u v σ)
    (d : routesWith R z t x y u v σ T B J) :
    routesWith R z t x y u v σ False B J := by
  obtain ⟨f,k⟩ := d
  refine ⟨f,?_⟩
  intro i
  obtain ⟨j,w,l,r,h⟩ := k i
  exact ⟨j,w,l,r,sheetArc.drop_ties b c h⟩
end Frontier

end Xinghan.Plane
