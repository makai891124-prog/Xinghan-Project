import RimProbeCutFactor

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

theorem cutBound.identity (h : cutBound E t) (u : E.card = 3*t)
    (f : V → Hue) :
    edgeReading E TwoBits.naming f = if edgeLegal E f then 1 else 0 := by
  split
  next k => exact h.one (x:=fun i => (f i).1) (y:=fun i => (f i).2) u k
  next k => exact edgeReading.illegal k TwoBits.naming

variable [Fintype V]

theorem cutBound.indicator (h : cutBound E t) (u : E.card = 3*t) (m : V → ℕ) :
    fieldMoment E (legalPanel E) m TwoBits.naming =
      ∑ f ∈ legalPanel E, spotReading m TwoBits.naming f := by
  apply Finset.sum_congr rfl
  intro f k
  rw [h.identity u f,ite_eq_left (legalPanel.mem.mp k),mul_one]
end Frontier

end Xinghan.Plane
