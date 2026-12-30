import RimProbeViewPair

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {π ρ : Fin 5 → Hue → Hue} {i j k : Fin 5} {Z : Fin 5 → Prop}

variable {y : Fin 5 → V} {β γ : Fin 5 → Bool} {s r : Fin 5}

def lookTimes (k : Fin 5) (b c : Bool) : ℤ :=
  ∑ i : Fin 5, if sideHue i b = sideHue (i+k) c then 1 else 0

lemma table5 (m : Fin 5 → ℤ) :
    (∑ i, m i) = m 0 + m 1 + m 2 + m 3 + m 4 := by
  have h := pent_five_sum m 0
  simpa only [zero_add] using h

lemma look_short (a b : Bool) : lookTimes 1 a b = if a = b then 0 else 3 := by
  rw [lookTimes,table5]
  cases a <;> cases b <;> decide

lemma look_long (a b : Bool) :
    lookTimes 2 a b + lookTimes 2 (!a) (!b) = if a = b then 3 else 0 := by
  unfold lookTimes
  rw [table5,table5]
  cases a <;> cases b <;> decide

def viewMass (T : Tables V) (p y : Fin 5 → V) (β : Fin 5 → Bool) : ℤ :=
  (orbitRows T p y 0 β).card

theorem FiveViews.mass (h : FiveViews E p y T) (s : Fin 5) (β : Fin 5 → Bool) :
    ((orbitRows T p y s β).card : ℤ) = viewMass T p y β :=
  congrArg _ (h.same s 0 β)

theorem FiveViews.mass_symm (h : FiveViews E p y T) (β : Fin 5 → Bool) :
    viewMass T p y (oppositeBits β) = viewMass T p y β :=
  congrArg (fun n : ℕ => (n : ℤ)) (h.opposite 0 β).symm

end Frontier

end Xinghan.Plane
