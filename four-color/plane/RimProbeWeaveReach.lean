import RimProbeWeaveArcs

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

/-- If no path from any listed start reaches any listed target,
    the number of requested gains is bounded by the deleted
    synchronization sites. No planarity assumption is used. -/
theorem closestSolo.barrier (m : Neighbours R) (p : closestSolo R z t x y u v)
    (a : z x ≠ t u) (g : Injective σ) (q : T ∨ CriticalNet R S)
    (k : ∀ i ∈ B, z i ≠ t i ∧ σ (z i) = t i)
    (d : ∀ i ∈ B, ∀ j ∈ B,
      ¬connect (sheetArc R z t x y u v σ F T) (.inl i) (.inr j)) : B.card ≤ F.card := by
  let L := sheetArc R z t x y u v σ F T
  let P := fun r => ∃ i ∈ B, connect L (.inl i) r
  have h : obeys L P := by
    rintro _ _ ⟨i,n,r⟩ e
    exact ⟨i,n,connect_trans r (connect_of_rel e)⟩
  have b := sheetArc.mask p.fst p.snd g q h
  apply le_trans _ (p.cut_bound m a g b (sheetArc.sync h))
  apply Finset.card_le_card
  intro i r
  have c : ¬ P (.inr i) := fun ⟨j,l,w⟩ => d j l i r w
  exact winSites.mem.mpr ⟨(k i r).1,.inl ⟨⟨i,r,connect_refl _⟩,c,(k i r).2⟩⟩

theorem closestSolo.cross (m : Neighbours R) (p : closestSolo R z t x y u v)
    (a : z x ≠ t u) (g : Injective σ) (q : T ∨ CriticalNet R S)
    (d : z i ≠ t i) (h : σ (z i) = t i) :
    connect (sheetArc R z t x y u v σ ∅ T) (.inl i) (.inr i) := by
  have r := obeys.reach (sheetArc R z t x y u v σ ∅ T) (.inl i)
  exact p.synchronize m a g (sheetArc.mask p.fst p.snd g q r)
    (sheetArc.sync r) d h (connect_refl _)
end Frontier

end Xinghan.Plane
