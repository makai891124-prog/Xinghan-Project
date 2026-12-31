import RimProbeEvenError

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

/-- In a single-error fibre based at a saturated field, the even rows
    are exactly two disjoint copies of the saturated partners. -/
theorem parityPile.top (h : cutBound E t) (d : E.card = 3*t)
    (m : maximalBits E t x) (e : V × V) :
    (parityPile E x e).card = 2 * (topPair E t x e).card := by
  have f : (parityPile E x e).filter (maximalBits E t) = topPair E t x e := by
    ext y
    rw [Finset.mem_filter,parityPile.mem,topPair.mem,shadeSet.mem,←missedOnly.mem]
    exact ⟨fun v => ⟨v.2,v.1.1⟩,fun v => ⟨⟨v.2,v.1.even⟩,v.1⟩⟩
  have w := Finset.card_filter_add_card_filter_not (s:=parityPile E x e) (maximalBits E t)
  rw [f,topPair.alternate h d m] at w
  omega

end Frontier

end Xinghan.Plane
