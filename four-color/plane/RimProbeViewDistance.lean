import RimProbeViewCount

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {π ρ : Fin 5 → Hue → Hue} {i j k : Fin 5} {Z : Fin 5 → Prop}

variable {y : Fin 5 → V} {β γ : Fin 5 → Bool} {s r : Fin 5}

def bitApart (β : Fin 5 → Bool) (i j : Fin 5) : ℤ := if β i = β j then 0 else 1

def bitDistance (M : (Fin 5 → Bool) → ℤ) (i j : Fin 5) :=
  ∑ β, M β * bitApart β i j

theorem FiveViews.short (h : FiveViews E p y T) (i : Fin 5) :
    pairLook T p y i 1 = 3 * bitDistance (viewMass T p y) i (i+1) := by
  rw [h.pair_sum,bitDistance,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  rw [look_short,bitApart]
  split
  · simp
  rw [mul_one,mul_comm]

lemma sum_opposite (F : (Fin 5 → Bool) → ℤ) :
    (∑ β, F (oppositeBits β)) = ∑ β, F β := by
  have e (β) : oppositeBits (oppositeBits β) = β := funext fun _ => Bool.not_not _
  apply Finset.sum_nbij' oppositeBits oppositeBits <;> simp [e]

theorem FiveViews.long (h : FiveViews E p y T) (i : Fin 5) :
    2 * pairLook T p y i 2 = 3 * (((labelsOn T p 0).card:ℤ)
      - bitDistance (viewMass T p y) i (i+2)) := by
  rw [two_mul,h.pair_sum,h.total 0,bitDistance]
  have w : (∑ β, viewMass T p y β * lookTimes 2 (β i) (β (i+2))) =
      ∑ β, viewMass T p y β * lookTimes 2 (!(β i)) (!(β (i+2))) := by
    have e := sum_opposite (fun β => viewMass T p y β * lookTimes 2 (β i) (β (i+2)))
    simp only [h.mass_symm] at e
    exact e.symm
  rw [congrArg ((∑ β, viewMass T p y β * lookTimes 2 (β i) (β (i+2))) + ·) w,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  rw [← mul_add,look_long,bitApart]
  split <;> simp [mul_comm]

end Frontier

end Xinghan.Plane
