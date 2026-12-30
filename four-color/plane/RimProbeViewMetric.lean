import RimProbeViewDistance

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {π ρ : Fin 5 → Hue → Hue} {i j k : Fin 5} {Z : Fin 5 → Prop}

variable {y : Fin 5 → V} {β γ : Fin 5 → Bool} {s r : Fin 5}

def seenPair (T : Tables V) (p y : Fin 5 → V) (i j : Fin 5) : ℤ :=
  ∑ s, ∑ f ∈ labelsOn T p s, if f (y i) = f (y j) then 1 else 0

def outerMetric (T : Tables V) (p y : Fin 5 → V) (i j : Fin 5) : ℤ :=
  if i = j then 0 else if j = i+1 ∨ i = j+1 then seenPair T p y i j
  else 3 * (labelsOn T p 0).card - 2 * seenPair T p y i j

lemma outerMetric_sym (T : Tables V) (p y : Fin 5 → V) (i j : Fin 5) :
    outerMetric T p y i j = outerMetric T p y j i := by
  have h : seenPair T p y i j = seenPair T p y j i := by
    unfold seenPair
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro f _
    simp only [eq_comm]
  simp only [outerMetric,h,eq_comm,or_comm]

lemma bitDistance_sym (M : (Fin 5 → Bool) → ℤ) (i j : Fin 5) :
    bitDistance M i j = bitDistance M j i := by
  apply Finset.sum_congr rfl
  intro β _
  simp only [bitApart,eq_comm]

lemma FiveViews.near_metric (h : FiveViews E p y T) (i : Fin 5) :
    outerMetric T p y i (i+1) = 3 * bitDistance (viewMass T p y) i (i+1) := by
  have n : ∀ a : Fin 5, a ≠ a+1 := by decide
  rw [outerMetric,ite_eq_right (n _),ite_eq_left (Or.inl rfl)]
  exact h.short i

lemma FiveViews.far_metric (h : FiveViews E p y T) (i : Fin 5) :
    outerMetric T p y i (i+2) = 3 * bitDistance (viewMass T p y) i (i+2) := by
  have n : ∀ a : Fin 5, a ≠ a+2 ∧ ¬ (a+2 = a+1 ∨ a = a+2+1) := by decide
  rw [outerMetric,ite_eq_right (n i).1,ite_eq_right (n i).2]
  change 3 * ((labelsOn T p 0).card:ℤ) - 2 * pairLook T p y i 2 = _
  rw [h.long]
  omega

end Frontier

end Xinghan.Plane
