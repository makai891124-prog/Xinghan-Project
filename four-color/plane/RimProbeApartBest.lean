import RimProbeApartPick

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

/-- All palettes can now be tested, including those containing both
    fault colours, even if those two colours happen to coincide. -/
theorem edgeBest.panel (m : Neighbours R) (s : CoversNames R S)
    (p : edgeBest R z t x y u v) (k : panelFill R z I f) (l : panelFill R t I g) :
    CanUse R Quad ∨ (splitCost z t I z t).card ≤ (splitCost z t I f g).card := by
  rcases k.refill m s p.fst with r|r
  · exact .inl r
  rcases l.refill m s p.snd with q|q
  · exact .inl q
  exact .inr ((k.cancel l).mp (p.small _ _ r q))

theorem edgeBest.minimum (m : CriticalNet R S) (p : edgeBest R z t x y u v)
    (I : Finset Hue) : IsLeast {n | ∃ F, enoughSplits R z t I F ∧ F.card = n}
      (splitCost z t I z t).card := by
  refine ⟨⟨_,enoughSplits.old _ _ _ _,rfl⟩,?_⟩
  rintro _ ⟨F,⟨f,g,k,l,h⟩,rfl⟩
  exact ((p.panel m.simple m.names k l).resolve_left m.failure).trans (Finset.card_le_card h)

theorem edgeBest.overlay (m : Neighbours R) (s : CoversNames R S)
    (p : edgeBest R z t x y u v) (d : z i ≠ t i)
    (b : z i ∈ I) (c : t i ∈ I) (k : overlayColour R z t I) : CanUse R Quad := by
  obtain ⟨f,h,l⟩ := enoughSplits.none_iff.mp ((overlayColour.iff ⟨_,b⟩).mp k)
  rcases p.panel m s h l with r|r
  · exact r
  have q : splitCost z t I f f = ∅ :=
    Finset.eq_empty_of_forall_notMem fun _ e => (splitCost.mem.mp e).2 rfl
  rw [q,Finset.card_empty] at r
  exact False.elim ((not_le.mpr (Finset.card_pos.mpr ⟨i,splitCost.mem.mpr ⟨⟨b,c⟩,d⟩⟩)) r)
end Frontier

end Xinghan.Plane
