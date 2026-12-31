import RimProbeCutTotal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

def bitLoss (E : Finset (V × V)) (t : ℕ) (x : V → Bool) :=
  2*t - shadeCount E x

theorem cutBound.loss (h : cutBound E t) (u : E.card = 3*t) (x y : V → Bool) :
    bitLoss E t x + bitLoss E t y + bitLoss E t (shadeMix x y) =
      2*badShade E (shadeHue x y) := by
  have a := h x
  have b := h y
  have c := h (shadeMix x y)
  have l := shadeMix.total E x y
  unfold bitLoss
  omega

theorem cutBound.triple (h : cutBound E t) (u : E.card = 3*t) (x y : V → Bool) :
    edgeLegal E (shadeHue x y) ↔
      maximalBits E t x ∧ maximalBits E t y ∧ maximalBits E t (shadeMix x y) := by
  have a := h x
  have b := h y
  have c := h (shadeMix x y)
  have l := shadeMix.total E x y
  rw [←badShade.none]
  unfold maximalBits
  omega

theorem cutBound.flat (h : cutBound E t) (u : E.card = 3*t)
    (k : edgeLegal E (shadeHue x y)) :
    shadeGap E x = t ∧ shadeGap E y = t ∧ shadeGap E (shadeMix x y) = t := by
  obtain ⟨r,s,v⟩ := (h.triple u _ _).mp k
  unfold maximalBits at r s v
  have a := shadeCount.both E x
  have b := shadeCount.both E y
  have c := shadeCount.both E (shadeMix x y)
  omega
end Frontier

end Xinghan.Plane
