import RimProbeWeaveRoute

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

theorem panelFill.update (k : panelFill R z I f) (l : panelFill R t I g) :
    edits (refillPanel z I f) (refillPanel t I g) =
      (edits z t \ jointPanel z t I) ∪ splitCost z t I f g := by
  rw [←k.edits_off l,←panelFill.edits_on]
  ext i
  rw [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
  tauto

/-- Moving a minimum split set carries the nearest-pair property
    forward, provided the exceptional edges remain exceptional. -/
theorem closestSolo.move (m : Neighbours R) (s : CoversNames R S)
    (p : closestSolo R z t x y u v) (a : z x ≠ t u)
    (b : z x ∉ I ∨ t u ∉ I) (k : panelFill R z I f) (l : panelFill R t I g)
    (q : (splitCost z t I f g).card ≤ (splitCost z t I z t).card) :
    CanUse R Quad ∨
      (closestSolo R (refillPanel z I f) (refillPanel t I g) x y u v ∧
       refillPanel z I f x ≠ refillPanel t I g u ∧
       edits (refillPanel z I f) (refillPanel t I g) =
         (edits z t \ jointPanel z t I) ∪ splitCost z t I f g) := by
  rcases k.refill m s p.fst with r|r
  · exact .inl r
  rcases l.refill m s p.snd with h|h
  · exact .inl h
  have d := k.distinct l a b
  exact .inr ⟨p.retarget a r h ((k.le l).mp q) d,d,k.update l⟩
end Frontier

end Xinghan.Plane
