import RimProbeSurplus

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}

variable {R : V → V → Prop} {f g : V → Hue}
variable {a b c d : V} {x y : Hue}

variable [Fintype V]

variable {S : V → V → Prop}

lemma sector_free (R : V → V → Prop) (f : V → Hue) :
    Flexible (allEdges R) (sector R f) := by
  apply any_union
  intro b g m x
  rw [single_switch_eq]
  exact sector_stable R f g m _ (.inl ⟨b,x,rfl⟩)

lemma chain_mono (m : ∀ i j, S i j → R i j) {p : V → Bool}
    (e : sameChain (allEdges S) p a b) : sameChain (allEdges R) p a b := by
  induction e with
  | refl => exact connect_refl _
  | tail _ d h =>
    obtain ⟨t,r⟩ := edge_same.mp d
    exact connect_trans h (connect_of_rel (edge_same.mpr
      ⟨via_all.mpr ((via_all.mp t).imp (m _ _) (m _ _)),r⟩))

/-- A switch upstairs may become several switches on the smaller graph. -/
theorem ink_mono (m : ∀ i j, S i j → R i j) (h : connect (inkStep R) f g) :
    connect (inkStep S) f g := by
  induction h with
  | refl => exact connect_refl _
  | @tail z _ _ e ih =>
    apply sector_mem.mp
    rcases e with ⟨b,v,rfl⟩|⟨σ,rfl⟩
    · rw [← single_switch_eq]
      exact sector_free S f b _ (sector_mem.mpr ih) _
        (fun _ _ t q => connect_trans q (chain_mono m t))
    · exact sector_stable S f _ (sector_mem.mpr ih) _ (.inr ⟨σ,rfl⟩)

theorem site_step (p : Kempe.Proper R f) (q : Kempe.Proper R g)
    (far : ∀ c, c ≠ a → f c = g c) : connect (inkStep R) f g := by
  apply sector_mem.mp
  exact move_one (sector_free R f)
    (fun σ _ e => sector_stable R f _ e _ (.inr ⟨σ,rfl⟩))
    (sector_mem.mpr (connect_refl _)) p q far

end Frontier

end Xinghan.Plane
