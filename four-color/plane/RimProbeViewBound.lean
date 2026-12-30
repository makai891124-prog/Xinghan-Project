import RimProbeViewTriangle

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {π ρ : Fin 5 → Hue → Hue} {i j k : Fin 5} {Z : Fin 5 → Prop}

variable {y : Fin 5 → V} {β γ : Fin 5 → Bool} {s r : Fin 5}

lemma FiveViews.bounded (h : FiveViews E p y T) (i j : Fin 5) :
    0 ≤ outerMetric T p y i j ∧ outerMetric T p y i j ≤ 3 * (labelsOn T p 0).card := by
  rw [h.metric,h.total]
  have w (β) : 0 ≤ viewMass T p y β := Int.natCast_nonneg _
  constructor
  · apply mul_nonneg (by decide)
    apply Finset.sum_nonneg
    intro β _
    apply mul_nonneg (w β)
    rw [bitApart]; split <;> decide
  apply mul_le_mul_of_nonneg_left _ (by decide)
  apply Finset.sum_le_sum
  intro β _
  rw [bitApart]
  split
  · rw [mul_zero];exact w _
  rw [mul_one]

theorem FiveViews.long_max (h : FiveViews E p y T) (i : Fin 5) :
    2 * seenPair T p y i (i+2) ≤ 3 * (labelsOn T p 0).card := by
  have d := (h.bounded i (i+2)).1
  have n : ∀ a : Fin 5, a ≠ a+2 ∧ ¬ (a+2 = a+1 ∨ a = a+2+1) := by decide
  rw [outerMetric,ite_eq_right (n i).1,ite_eq_right (n i).2] at d
  exact sub_nonneg.mp d

theorem FiveViews.long_if_near_zero (h : FiveViews E p y T)
    (u : seenPair T p y i (i+1) = 0) (v : seenPair T p y (i+1) (i+2) = 0) :
    2 * seenPair T p y i (i+2) = 3 * (labelsOn T p 0).card := by
  have q := (h.three i).1
  have a : pairLook T p y i 1 = 0 := u
  have b : pairLook T p y (i+1) 1 = 0 := by
    change seenPair T p y (i+1) (i+1+1) = 0
    rw [add_assoc];exact v
  rw [a,b,zero_add,zero_add] at q
  exact le_antisymm (h.long_max i) q

end Frontier

end Xinghan.Plane
