import RimProbeBlockSelections

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {b : Bool} {w : I → Hue} {s : Bool → ℤ}
variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T : Tables V} {f : V → Hue}

variable [Fintype I] {D : (I → Hue) → Prop} {price : (I → Hue) → ℤ}
variable {U : Finset I} {q : Hue}

/-- Plane information and closure are retained separately. The predicate D
    can encode any restriction satisfied by every row, including a failed fill. -/
structure BlockOrbit (b : Bool) (P : I → I → Prop) (D : (I → Hue) → Prop)
    (w : I → Hue) : Prop where
  disk : DiskOrder P
  same : ∀ ⦃i j⦄, P i j → lane b (w i) = lane b (w j)
  kept : ∀ U ∈ selections P, D (untilAt b (· ∈ U) w)

theorem BlockOrbit.start (h : BlockOrbit b P D w) : D w := by
  have l := h.kept _ (root_selection P)
  have q : untilAt b (· ∈ (∅ : Finset I)) w = w := by
    funext i
    simp [untilAt]
  rwa [q] at l

theorem batch_orbit (z : Batch b A u (live I) T) (d : ∀ g ∈ T, D (g ∘ u))
    (e : f ∈ T) : BlockOrbit b (pullDisk A u) D (f ∘ u) := by
  refine ⟨z.disk,fun _ _ t => z.agree _ e t,?_⟩
  intro U m
  have q := in_selections.mp m
  rw [← inner_move z q f]
  exact d _ (move_stays z q f e)

/-- To test a score on all actual records it suffices to test each
    noncrossing block orbit allowed by D. -/
theorem orbit_floor [Fintype V] (z : diskOrderOn E u) (m : Flexible E T)
    (d : ∀ f ∈ T, D (f ∘ u)) (b : Bool) (price : (I → Hue) → ℤ)
    (certificate : ∀ P w, BlockOrbit b P D w → 0 ≤ selectPrice b P price w) :
    0 ≤ ∑ f ∈ T, price (f ∘ u) := by
  rw [← Finset.sum_fiberwise T (fun f => lane b ∘ f) (fun f => price (f ∘ u))]
  apply Finset.sum_nonneg
  intro p _
  refine le_trans (b := ∑ f ∈ subtable b T p, price (f ∘ u)) ?_ (le_of_eq ?eq)
  case eq =>
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext
    simp [subtable]
  have q := by_lane z m b p
  apply batch_floor q
  intro f h
  apply certificate
  apply batch_orbit q _ h
  intro g e
  exact d g (show g ∈ T ∧ lane b ∘ g = p by simpa only [subtable,Finset.mem_filter] using e).1

end Frontier

end Xinghan.Plane
