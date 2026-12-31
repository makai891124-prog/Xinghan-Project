import RimProbeWeaveReach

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

theorem closestSolo.cross_full (m : Neighbours R) (p : closestSolo R z t x y u v)
    (a : z x ≠ t u) (g : Injective σ) (d : z i ≠ t i) (h : σ (z i) = t i) :
    connect (sheetArc R z t x y u v σ ∅ True) (.inl i) (.inr i) :=
  p.cross m a g (.inl trivial) d h

theorem closestSolo.cross_no_ties (m : CriticalNet R S) (p : closestSolo R z t x y u v)
    (a : z x ≠ t u) (g : Injective σ) (d : z i ≠ t i) (h : σ (z i) = t i) :
    connect (sheetArc R z t x y u v σ ∅ False) (.inl i) (.inr i) :=
  p.cross m.simple a g (.inr m) d h

theorem closestSolo.cross_many (m : Neighbours R) (p : closestSolo R z t x y u v)
    (a : z x ≠ t u) (g : Injective σ) (q : T ∨ CriticalNet R S)
    (k : ∀ i ∈ B, z i ≠ t i ∧ σ (z i) = t i) (d : F.card < B.card) :
    ∃ i ∈ B, ∃ j ∈ B,
      connect (sheetArc R z t x y u v σ F T) (.inl i) (.inr j) := by
  by_contra! r
  exact (not_le.mpr d) (p.barrier m a g q k r)
end Frontier

end Xinghan.Plane
