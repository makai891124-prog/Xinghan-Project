import RimProbeWeaveStitch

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

theorem closestSolo.split_minimum (m : CriticalNet R S)
    (p : closestSolo R z t x y u v) (a : z x ≠ t u) (b : z x ∉ I ∨ t u ∉ I) :
    IsLeast {n | ∃ F, enoughSplits R z t I F ∧ F.card = n}
      (splitCost z t I z t).card := by
  refine ⟨⟨_,enoughSplits.old _ _ _ _,rfl⟩,?_⟩
  rintro _ ⟨F,d,rfl⟩
  exact (p.split_lower m.simple m.names a b d).resolve_left m.failure

/-- With no split allowed, the two subgraphs must literally use
    one common labelling of their vertices. -/
theorem enoughSplits.none_iff :
    enoughSplits R z t I ∅ ↔ ∃ f, panelFill R z I f ∧ panelFill R t I f := by
  constructor
  · rintro ⟨f,g,k,l,h⟩
    have a (i : S) (r : t i ∈ I) : (if t i ∈ I then
        (if z i ∈ I then f i else g i) else f i) = g i := by
      rw [ite_eq_left r]
      split
      next e =>
        by_contra b
        exact Finset.notMem_empty i (h (splitCost.mem.mpr ⟨⟨e,r⟩,b⟩))
      rfl
    let p := fun i => if t i ∈ I then (if z i ∈ I then f i else g i) else f i
    have b (i : S) (r : z i ∈ I) : p i = f i := by simp [p,r]
    have d (i : S) (r : t i ∈ I) : p i = g i := a i r
    refine ⟨p,⟨?_,?_⟩,?_,?_⟩
    · intro i r
      rw [b i r]
      exact k.inside _ r
    · intro i j e r s v
      rw [b i r,b j s]
      exact k.proper i j e r s v
    · intro i r
      rw [d i r]
      exact l.inside _ r
    intro i j e r s v
    rw [d i r,d j s]
    exact l.proper i j e r s v
  rintro ⟨f,k,l⟩
  refine ⟨f,f,k,l,?_⟩
  exact fun _ e => False.elim ((splitCost.mem.mp e).2 rfl)
end Frontier

end Xinghan.Plane
