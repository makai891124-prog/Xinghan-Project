import RimProbeViewMetric

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {π ρ : Fin 5 → Hue → Hue} {i j k : Fin 5} {Z : Fin 5 → Prop}

variable {y : Fin 5 → V} {β γ : Fin 5 → Bool} {s r : Fin 5}

theorem FiveViews.metric (h : FiveViews E p y T) (i j : Fin 5) :
    outerMetric T p y i j = 3 * bitDistance (viewMass T p y) i j := by
  have e : ∀ a b : Fin 5, b = a ∨ b = a+1 ∨ b = a+2 ∨ a = b+1 ∨ a = b+2 := by decide
  rcases e i j with d|d|d|d|d
  · subst j
    simp [outerMetric,bitDistance,bitApart]
  · rw [d];exact h.near_metric i
  · rw [d];exact h.far_metric i
  · rw [outerMetric_sym,bitDistance_sym,d]
    exact h.near_metric j
  rw [outerMetric_sym,bitDistance_sym,d]
  exact h.far_metric j

def bitWeight (β : Fin 5 → Bool) (a : Fin 5 → ℤ) (b : Bool) :=
  ∑ i, if β i = b then a i else 0

lemma bit_total (β : Fin 5 → Bool) (a : Fin 5 → ℤ) :
    bitWeight β a true + bitWeight β a false = ∑ i, a i := by
  unfold bitWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases β i <;> simp

lemma bit_cross (β : Fin 5 → Bool) (a : Fin 5 → ℤ) (i j : Fin 5) :
    a i * a j * bitApart β i j =
      (if β i = true then a i else 0) * (if β j = false then a j else 0) +
      (if β i = false then a i else 0) * (if β j = true then a j else 0) := by
  unfold bitApart
  cases β i <;> cases β j <;> simp

lemma bit_square (β : Fin 5 → Bool) (a : Fin 5 → ℤ) :
    (∑ i, ∑ j, a i * a j * bitApart β i j) = 2 * bitWeight β a true * bitWeight β a false := by
  simp_rw [bit_cross,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  unfold bitWeight
  ring

end Frontier

end Xinghan.Plane
