import RimProbeViewCross

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {π ρ : Fin 5 → Hue → Hue} {i j k : Fin 5} {Z : Fin 5 → Prop}

variable {y : Fin 5 → V} {β γ : Fin 5 → Bool} {s r : Fin 5}

def outerForm (T : Tables V) (p y : Fin 5 → V) (a : Fin 5 → ℤ) : ℤ :=
  ∑ i, ∑ j, a i * a j * outerMetric T p y i j

lemma three_sum5 (F : Fin 5 → Fin 5 → (Fin 5 → Bool) → ℤ) :
    (∑ i, ∑ j, ∑ β, F i j β) = ∑ β, ∑ i, ∑ j, F i j β := by
  have t (i) := Finset.sum_comm (s:=(Finset.univ : Finset (Fin 5)))
    (t:=(Finset.univ : Finset (Fin 5 → Bool))) (f:=F i)
  simp_rw [t]
  rw [Finset.sum_comm]

theorem FiveViews.form (h : FiveViews E p y T) (a : Fin 5 → ℤ) :
    outerForm T p y a =
    ∑ β, 6 * viewMass T p y β * bitWeight β a true * bitWeight β a false := by
  unfold outerForm
  simp_rw [h.metric,bitDistance,Finset.mul_sum]
  rw [three_sum5]
  apply Finset.sum_congr rfl
  intro β _
  have z (i j) : a i * a j * (3 * (viewMass T p y β * bitApart β i j)) =
      3 * viewMass T p y β * (a i * a j * bitApart β i j) := by ring
  simp_rw [z,← Finset.mul_sum,bit_square]
  ring

theorem FiveViews.hypermetric (h : FiveViews E p y T) (a : Fin 5 → ℤ)
    (u : (∑ i, a i) = 0 ∨ (∑ i, a i) = 1) : outerForm T p y a ≤ 0 := by
  rw [h.form]
  apply Finset.sum_nonpos
  intro β _
  have t := bit_total β a
  have w : bitWeight β a true * bitWeight β a false ≤ 0 := by
    by_cases m : bitWeight β a true ≤ 0
    · exact mul_nonpos_of_nonpos_of_nonneg m (by omega)
    exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  rw [mul_assoc]
  apply mul_nonpos_of_nonneg_of_nonpos _ w
  exact mul_nonneg (by decide) (Int.natCast_nonneg _)

end Frontier

end Xinghan.Plane
