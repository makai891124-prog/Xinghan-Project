import RimProbeWeaveReturn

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

/-- A nonempty portion of the difference set away from the
    distinguished edge cannot be closed under the forcing arrows.
    No failure or minimal-counterexample hypothesis is needed. -/
theorem closestSolo.leave (m : Neighbours R) (p : closestSolo R z t x y x y)
    (a : z x ≠ t x) (b : F.Nonempty) (k : F ⊆ edits z t)
    (r : x ∉ F) (s : y ∉ F) :
    ∃ i ∈ F, ∃ j ∈ edits z t, j ∉ F ∧ forceArc R z t i j := by
  by_contra! h
  let U : S → Prop := fun i => i ∈ F
  have q : keepsArcs R z t U := by
    intro i j d e
    exact by_contra fun n => h i d j (p.fst.force_inside p.snd a e).2 n e
  obtain ⟨v,w⟩ := p.fst.join m p.snd q (fun d => False.elim (r d))
    (fun d => False.elim (s d))
  have d := p.small _ _ v p.snd w rfl
  have u : edits (copyOn z t U) t ⊆ edits z t := by
    intro i g
    rw [edits.mem] at g ⊢
    by_cases e : U i
    · exact False.elim (g (copyOn.in_set e _ _))
    rwa [copyOn.out_set e] at g
  obtain ⟨i,e⟩ := b
  have l := k e
  rw [←Finset.eq_of_subset_of_card_le u d] at l
  exact edits.mem.mp l (copyOn.in_set (show U i from e) z t)

theorem closestSolo.enter (m : Neighbours R) (p : closestSolo R z t x y x y)
    (a : z x ≠ t x) (b : F.Nonempty) (k : F ⊆ edits z t)
    (r : x ∉ F) (s : y ∉ F) :
    ∃ i ∈ F, ∃ j ∈ edits z t, j ∉ F ∧ forceArc R z t j i := by
  rw [edits.swap t z] at k ⊢
  obtain ⟨i,q,j,v,d,e⟩ := p.swap.leave m a.symm b k r s
  exact ⟨i,q,j,v,d,e.back m⟩
end Frontier

end Xinghan.Plane
