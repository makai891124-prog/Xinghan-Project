import RimProbeApartWay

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

variable {a₀ : Hue} {v₀ : V} {p : Fin 5 → V}
variable {f g : ↥(S.erase v₀) → Hue}

/-- Before trying to fill the centre, any two colourings of its deletion
    can be compared, with independent choices at every vertex. -/
theorem FullFan.path_or_fill (h : FullFan R v₀ p) (m : Neighbours R) (s : CoversNames R S)
    (b : edgeLegal (arcPorts R (S.erase v₀)) f)
    (c : edgeLegal (arcPorts R (S.erase v₀)) g) (a : Hue) :
    CanUse R Quad ∨ rimRoute R f g (h.portRing m s) a := by
  by_cases r : rimRoute R f g (h.portRing m s) a
  · exact .inr r
  obtain ⟨l,_,d,k⟩ := (rimRoute.iff m b c).mp r
  exact .inl ((h.port_close m s).mp ⟨l,legalPanel.mem.mpr d,a,k⟩)

theorem FullFan.path_of_relabel (h : FullFan R v₀ p) (m : Neighbours R) (s : CoversNames R S)
    (b : edgeLegal (arcPorts R (S.erase v₀)) f)
    (c : edgeLegal (arcPorts R (S.erase v₀)) g) (a : Hue) (q : Injective σ) :
    CanUse R Quad ∨ rimRoute R f (σ ∘ g) (h.portRing m s) a :=
  h.path_or_fill m s b (recolour_legal m c q) a

end Frontier

end Xinghan.Plane
