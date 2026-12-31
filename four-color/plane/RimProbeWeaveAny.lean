import RimProbeGridCycle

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

/-- Both records can be changed, even their marks. Only the two
    prescribed edges and inequality of the new marks must survive. -/
theorem closestSolo.both (p : closestSolo R z t x y u v) (a : z x ≠ t u)
    (b : soloPaint R d₁ x y) (c : soloPaint R d₂ u v) (q : d₁ x ≠ d₂ u) :
    (edits z t).card ≤ (edits d₁ d₂).card := by
  let f := Equiv.swap (d₁ x) (z x)
  have h : f (d₁ x) = z x := Equiv.swap_apply_left _ _
  let g := Equiv.swap (f (d₂ u)) (t u)
  have k : z x ≠ f (d₂ u) := fun r => q (f.injective (h.trans r))
  have l : g (f (d₁ x)) = z x := by
    rw [h]
    exact Equiv.swap_apply_of_ne_of_ne k a
  have s : g (f (d₂ u)) = t u := Equiv.swap_apply_left _ _
  have w := g.injective.comp f.injective
  have r := p.small _ _ (b.rename w) (c.rename w) l s
  rwa [edits.rename _ _ w] at r

theorem closestSolo.both_cost (p : closestSolo R z t x y u v) (a : z x ≠ t u)
    (b : soloPaint R d₁ x y) (c : soloPaint R d₂ u v) (q : d₁ x ≠ d₂ u) :
    (edits z t \ edits d₁ d₂).card ≤ (edits d₁ d₂ \ edits z t).card := by
  have r := p.both a b c q
  have h := Finset.card_sdiff_add_card_inter (edits z t) (edits d₁ d₂)
  have k := Finset.card_sdiff_add_card_inter (edits d₁ d₂) (edits z t)
  rw [Finset.inter_comm] at h
  omega
end Frontier

end Xinghan.Plane
