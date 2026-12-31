import RimProbeWeaveSector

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

/-- Split a shared vertex exactly when the two refills disagree
    there. The original refills provide an upper bound, even when
    the whole graph has no legal colouring supplied as input. -/
def enoughSplits (R : V → V → Prop) (z t : S → Hue) (I : Finset Hue) (F : Finset S) :=
  ∃ f g, panelFill R z I f ∧ panelFill R t I g ∧ splitCost z t I f g ⊆ F

theorem enoughSplits.old (R : V → V → Prop) (z t : S → Hue) (I : Finset Hue) :
    enoughSplits R z t I (splitCost z t I z t) :=
  ⟨z,t,panelFill.old _ _ _,panelFill.old _ _ _,Finset.Subset.refl _⟩

theorem closestSolo.panel_bound (m : Neighbours R) (s : CoversNames R S)
    (p : closestSolo R z t x y u v) (a : z x ≠ t u)
    (b : z x ∉ I ∨ t u ∉ I) (k : panelFill R z I f) (l : panelFill R t I g) :
    CanUse R Quad ∨ (splitCost z t I z t).card ≤ (splitCost z t I f g).card := by
  rcases k.refill m s p.fst with q|q
  · exact .inl q
  rcases l.refill m s p.snd with r|r
  · exact .inl r
  exact .inr ((k.cancel l).mp (p.both a q r (k.distinct l a b)))

theorem closestSolo.split_lower (m : Neighbours R) (s : CoversNames R S)
    (p : closestSolo R z t x y u v) (a : z x ≠ t u)
    (b : z x ∉ I ∨ t u ∉ I) (q : enoughSplits R z t I F) :
    CanUse R Quad ∨ (splitCost z t I z t).card ≤ F.card := by
  obtain ⟨f,g,k,l,d⟩ := q
  exact (p.panel_bound m s a b k l).imp_right (fun h => h.trans (Finset.card_le_card d))
end Frontier

end Xinghan.Plane
