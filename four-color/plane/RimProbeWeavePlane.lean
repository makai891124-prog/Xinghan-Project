import RimProbeWeaveLong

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

theorem closestSolo.split_contact (m : Neighbours R) (s : CoversNames R S)
    (p : closestSolo R z t x y x y) (a : z x ≠ t x)
    (b : z x ∉ I ∨ t x ∉ I) (k : enoughSplits R z t I H)
    (d : H.card ≤ (splitCost z t I z t).card)
    (q : shutIn R F H) : CanUse R Quad ∨ touchesBoth R z t I F := by
  obtain ⟨f,g,v,w,c⟩ := k
  rcases p.panel_bound m s a b v w with r|r
  · exact .inl r
  have e := Finset.eq_of_subset_of_card_le c (d.trans r)
  rw [←e] at q d
  exact p.boundary m s a b v w d q

/-- One split forces two different neighbours in opposite panels. -/
theorem closestSolo.single_contact (m : Neighbours R) (s : CoversNames R S)
    (p : closestSolo R z t x y x y) (a : z x ≠ t x)
    (b : z x ∉ I ∨ t x ∉ I) (k : enoughSplits R z t I {i})
    (d : (splitCost z t I z t).Nonempty) :
    CanUse R Quad ∨ ∃ j w : S, j ≠ w ∧ R i j ∧ R i w ∧
      panelOnly z t I j ∧ panelOnly t z I w := by
  have h : ({i} : Finset S).card ≤ (splitCost z t I z t).card := by
    rw [Finset.card_singleton]
    exact Finset.card_pos.mpr d
  rcases p.split_contact m s a b k h (shutIn.all _ (Finset.singleton_nonempty _)) with
    r|⟨⟨l,u,j,e,f⟩,⟨v,c,w,r,g⟩⟩
  · exact .inl r
  rw [Finset.mem_singleton.mp u] at e
  rw [Finset.mem_singleton.mp c] at r
  exact .inr ⟨j,w,fun q => g.2 (q ▸ f.1),e,r,f,g⟩
end Frontier

end Xinghan.Plane
