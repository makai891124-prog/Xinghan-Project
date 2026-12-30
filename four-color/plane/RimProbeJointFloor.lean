import RimProbeOrbitTest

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

variable [Fintype V] {K : Type} [Fintype K]

omit [LinearOrder I] [Fintype I] [Fintype V] in
theorem rename_price (u : I → V) (T : Tables V) (price : (I → Hue) → ℤ)
    (ren : ∀ σ : Hue ≃ Hue, ∀ f ∈ T, σ ∘ f ∈ T) (σ : Hue ≃ Hue) :
    (∑ f ∈ T, price (σ ∘ f ∘ u)) = ∑ f ∈ T, price (f ∘ u) := by
  apply Finset.sum_nbij' (fun f => σ ∘ f) (fun f => σ.symm ∘ f) (ren σ) (ren σ.symm)
  · intro f _
    exact funext fun i => σ.symm_apply_apply (f i)
  · intro f _
    exact funext fun i => σ.apply_symm_apply (f i)
  exact fun _ _ => rfl

/-- Each test may exchange colour names before taking the projection.
    Only the pointwise bound must couple tests on the same row. -/
theorem joint_floor (z : diskOrderOn E u) (m : Flexible E T)
    (d : ∀ f ∈ T, D (f ∘ u)) (ren : ∀ σ : Hue ≃ Hue, ∀ f ∈ T, σ ∘ f ∈ T)
    (b : K → Bool) (σ : K → Hue ≃ Hue) (fee : K → (I → Hue) → ℤ)
    (price : (I → Hue) → ℤ)
    (cert : ∀ k P w, BlockOrbit (b k) P D w → 0 ≤ selectPrice (b k) P (fee k) w)
    (cap : ∀ w, D w → (∑ k, fee k (σ k ∘ w)) ≤ price w) :
    0 ≤ ∑ f ∈ T, price (f ∘ u) := by
  refine le_trans (b := ∑ f ∈ T, ∑ k, fee k (σ k ∘ f ∘ u)) ?_
    (Finset.sum_le_sum fun f e => cap _ (d f e))
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro k _
  rw [rename_price u T (fee k) ren (σ k)]
  exact orbit_floor z m d (b k) (fee k) (cert k)

end Frontier

end Xinghan.Plane
