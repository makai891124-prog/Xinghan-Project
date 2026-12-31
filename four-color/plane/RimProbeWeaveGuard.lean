import RimProbeWeaveCount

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

variable {I : Finset Hue} {f g : S → Hue}

theorem closestSolo.from_overlay (m : Neighbours R) (s : CoversNames R S)
    (p : closestSolo R z t x y u v) (a : z x ≠ t u)
    (b : z x ∉ I ∨ t u ∉ I) (d : z i ≠ t i) (h : z i ∈ I) (r : t i ∈ I)
    (k : overlayColour R z t I) : CanUse R Quad := by
  have w := p.split_lower m s a b ((overlayColour.iff ⟨_,h⟩).mp k)
  apply w.resolve_right
  have l := Finset.card_pos.mpr
    (show (splitCost z t I z t).Nonempty from ⟨i,splitCost.mem.mpr ⟨⟨h,r⟩,d⟩⟩)
  simpa only [Finset.card_empty,not_le] using l

/-- In particular a three-colour overlay, omitting one marked
    colour, could certify the existence of a legal four-colouring. -/
theorem closestSolo.drop_colour (m : Neighbours R) (s : CoversNames R S)
    (p : closestSolo R z t x y u v) (a : z x ≠ t u)
    (d : z i ≠ t i) (h : z i ≠ z x) (r : t i ≠ z x)
    (k : overlayColour R z t (Finset.univ.erase (z x))) : CanUse R Quad :=
  p.from_overlay m s a (.inl (Finset.notMem_erase _ _)) d
    (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨r,Finset.mem_univ _⟩) k
end Frontier

end Xinghan.Plane
