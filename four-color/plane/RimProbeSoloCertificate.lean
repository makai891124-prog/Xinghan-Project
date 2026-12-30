import RimProbeJointFloor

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

/-- Separate out the single-position target. The general dual certificate
    on arbitrary cyclic lengths is a hypothesis here. -/
theorem solo_certificate (z : diskOrderOn E u) (m : Flexible E T)
    (d : ∀ f ∈ T, D (f ∘ u)) (ren : ∀ σ : Hue ≃ Hue, ∀ f ∈ T, σ ∘ f ∈ T)
    (b : K → Bool) (σ : K → Hue ≃ Hue) (fee : K → (I → Hue) → ℤ)
    (i : I) (unit : ℤ) (pos : 0 < unit)
    (cert : ∀ k P w, BlockOrbit (b k) P D w → 0 ≤ selectPrice (b k) P (fee k) w)
    (cap : ∀ w, D w → (∑ k, fee k (σ k ∘ w)) ≤
      unit * (3 - 5 * (if alone w i then 1 else 0))) :
    5 * (T.filter (fun f => alone (f ∘ u) i)).card ≤ 3 * T.card := by
  have t := joint_floor z m d ren b σ fee
    (fun w => unit * (3 - 5 * (if alone w i then 1 else 0))) cert cap
  rw [← Finset.mul_sum] at t
  have q := nonneg_of_mul_nonneg_right t pos
  rw [Finset.sum_sub_distrib,Finset.sum_const,← Finset.mul_sum,Finset.sum_boole,
    nsmul_eq_mul,mul_comm (T.card:ℤ)] at q
  have v := sub_nonneg.mp q
  exact_mod_cast v

/-- A negative upper bound would rule out all the rows. -/
theorem no_records (z : diskOrderOn E u) (m : Flexible E T)
    (d : ∀ f ∈ T, D (f ∘ u)) (ren : ∀ σ : Hue ≃ Hue, ∀ f ∈ T, σ ∘ f ∈ T)
    (b : K → Bool) (σ : K → Hue ≃ Hue) (fee : K → (I → Hue) → ℤ)
    (cert : ∀ k P w, BlockOrbit (b k) P D w → 0 ≤ selectPrice (b k) P (fee k) w)
    (cap : ∀ w, D w → (∑ k, fee k (σ k ∘ w)) ≤ -1) : T = ∅ := by
  have t := joint_floor z m d ren b σ fee (fun _ => -1) cert cap
  rw [Finset.sum_const,nsmul_eq_mul,mul_neg,mul_one] at t
  exact Finset.card_eq_zero.mp (by omega)

end Frontier

end Xinghan.Plane
