import RimProbeEvenFlag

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

lemma topPair.alternate (h : cutBound E t) (d : E.card = 3*t)
    (m : maximalBits E t x) :
    ((parityPile E x e).filter (fun y => ¬ maximalBits E t y)).card =
      (topPair E t x e).card := by
  have g (y : V → Bool) :
      y ∈ (parityPile E x e).filter (fun i => ¬ maximalBits E t i) ↔
        shadeMix y x ∈ topPair E t x e := by
    rw [Finset.mem_filter,parityPile.mem,topPair.mem,shadeSet.mem,←missedOnly.mem,and_assoc]
    constructor
    · rintro ⟨k,p⟩
      exact ⟨(missedOnly.other h d m k).mp p,missedOnly.mix k⟩
    rintro ⟨p,k⟩
    have a := missedOnly.mix k
    rw [shadeMix.double] at a
    exact ⟨a,(missedOnly.other h d m a).mpr p⟩
  refine Finset.card_bij (fun y _ => shadeMix y x) (fun i k => (g i).mp k)
    (fun _ _ _ _ v => (shadeMix.cancel _ _ _).mp v) ?_
  intro i k
  rw [←shadeMix.double x i] at k
  exact ⟨shadeMix i x,(g _).mpr k,shadeMix.double x i⟩

end Frontier

end Xinghan.Plane
