import RimProbeEvenWall

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable {z : V → Bool} {e j : V × V}

variable [Fintype V]

def parityPile (E : Finset (V × V)) (x : V → Bool) (e : V × V) :=
  (missedOnly E x e).filter fun y => Even (shadeCount E y)

lemma parityPile.mem : y ∈ parityPile E x e ↔
    y ∈ missedOnly E x e ∧ Even (shadeCount E y) := Finset.mem_filter

lemma missedOnly.cost (h : cutBound E t) (d : E.card = 3*t)
    (m : maximalBits E t x) (k : y ∈ missedOnly E x e) :
    bitLoss E t y + bitLoss E t (shadeMix y x) = 2 := by
  have a := missedOnly.mem.mp k
  have l : badShade E (shadeHue y x) = 1 := by
    rw [←uncovered.bad,uncovered.symm,a,Finset.card_singleton]
  have w := h.loss d y x
  rw [show bitLoss E t x = 0 from Nat.sub_eq_zero_of_le (le_of_eq (Eq.symm m)),l] at w
  omega

lemma missedOnly.other (h : cutBound E t) (d : E.card = 3*t)
    (m : maximalBits E t x) (k : y ∈ missedOnly E x e) :
    (Even (shadeCount E y) ∧ ¬ maximalBits E t y) ↔ maximalBits E t (shadeMix y x) := by
  have a := missedOnly.cost h d m k
  have i := h y
  have j := h (shadeMix y x)
  unfold bitLoss at a
  simp only [Nat.even_iff,maximalBits]
  omega

end Frontier

end Xinghan.Plane
