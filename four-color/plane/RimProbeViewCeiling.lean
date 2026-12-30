import RimProbeViewBound

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {π ρ : Fin 5 → Hue → Hue} {i j k : Fin 5} {Z : Fin 5 → Prop}

variable {y : Fin 5 → V} {β γ : Fin 5 → Bool} {s r : Fin 5}

lemma bit_limit (β : Fin 5 → Bool) :
    (∑ i, ∑ j, bitApart β i j) ≤ 12 := by
  let a : Fin 5 → ℤ := fun _ => 1
  have v := bit_total β a
  have n : (∑ i, a i) = 5 := by simp [a]
  rw [n] at v
  have r := bit_square β a
  simp only [a,one_mul] at r
  rw [r]
  change 2 * bitWeight β a true * bitWeight β a false ≤ 12
  let m := bitWeight β a true
  have k : 0 ≤ (m - 2) * (m - 3) := by
    by_cases h : m ≤ 2
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact mul_nonneg (by omega) (by omega)
  have t : bitWeight β a false = 5 - m := by unfold m; omega
  rw [t]
  unfold m at *
  linarith

theorem FiveViews.sum_bound (h : FiveViews E p y T) :
    (∑ i, ∑ j, outerMetric T p y i j) ≤ 36 * (labelsOn T p 0).card := by
  simp_rw [h.metric,bitDistance,Finset.mul_sum]
  rw [three_sum5,h.total,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro β _
  simp_rw [← Finset.mul_sum]
  have m : 0 ≤ viewMass T p y β := Int.natCast_nonneg _
  have r := mul_le_mul_of_nonneg_left (bit_limit β) m
  omega

end Frontier

end Xinghan.Plane
