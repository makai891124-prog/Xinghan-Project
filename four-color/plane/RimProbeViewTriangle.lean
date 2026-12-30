import RimProbeViewExit

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {π ρ : Fin 5 → Hue → Hue} {i j k : Fin 5} {Z : Fin 5 → Prop}

variable {y : Fin 5 → V} {β γ : Fin 5 → Bool} {s r : Fin 5}

lemma bit_triangle (β : Fin 5 → Bool) (i j k : Fin 5) :
    bitApart β i k ≤ bitApart β i j + bitApart β j k ∧
    bitApart β i j + bitApart β j k + bitApart β i k ≤ 2 := by
  unfold bitApart
  cases β i <;> cases β j <;> cases β k <;> decide

lemma bitDistance_triangle (M : (Fin 5 → Bool) → ℤ) (r : ∀ β, 0 ≤ M β) (i j k : Fin 5) :
    bitDistance M i k ≤ bitDistance M i j + bitDistance M j k ∧
    bitDistance M i j + bitDistance M j k + bitDistance M i k ≤ 2 * ∑ β, M β := by
  unfold bitDistance
  constructor
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro β _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (bit_triangle β i j k).1 (r β)
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro β _
  rw [← mul_add,← mul_add,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (bit_triangle β i j k).2 (r β)

theorem FiveViews.three (h : FiveViews E p y T) (i : Fin 5) :
    let U := pairLook T p y i 2
    let A := pairLook T p y i 1
    let B := pairLook T p y (i+1) 1
    let K : ℤ := (labelsOn T p 0).card
    3*K ≤ A+B+2*U ∧ A+B ≤ 3*K+2*U ∧ A+2*U ≤ B+3*K ∧ B+2*U ≤ A+3*K := by
  dsimp only
  have g (β) : 0 ≤ viewMass T p y β := Int.natCast_nonneg _
  have r := bitDistance_triangle _ g i (i+1) (i+2)
  have a := (bitDistance_triangle _ g i (i+2) (i+1)).1
  have b := (bitDistance_triangle _ g (i+1) i (i+2)).1
  rw [bitDistance_sym _ (i+2) (i+1)] at a
  rw [bitDistance_sym _ (i+1) i] at b
  have c := h.long i
  rw [h.short,h.short,show i+1+1 = i+2 by rw [add_assoc];rfl]
  rw [← h.total 0] at r
  omega

end Frontier

end Xinghan.Plane
