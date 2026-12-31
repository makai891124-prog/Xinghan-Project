import RimProbeCutSquare

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable [Fintype V]

theorem cutBound.mate (h : cutBound E t) (u : E.card = 3*t)
    (p : ∀ v, m v ≤ 3) :
    fieldMoment E (legalPanel E) (dotMate ∘ m) TwoBits.naming =
      (fieldMoment E (legalPanel E) m TwoBits.naming)^2 := by
  rw [h.indicator u,h.indicator u,dotMate.square TwoBits.naming]
  exact Finset.sum_congr rfl fun i _ => spotReading.mate _ p _

theorem cutBound.parities (h : cutBound E t) (u : E.card = 3*t)
    (p : ∀ v, m v ≤ 3) :
    tipCount E.toList (dotMate ∘ m) % 2 = 1 ↔ tipCount E.toList m % 2 = 1 := by
  rw [←fieldMoment.parity _ _ TwoBits.naming,←fieldMoment.parity _ _ TwoBits.naming,
    h.mate u p]
  exact ⟨fun a g => a (by rw [g];simp),fun a => pow_ne_zero 2 a⟩

def dotTally (m : V → ℕ) (d : ℕ) := (Finset.univ.filter fun i => m i = d).card

theorem dotMate.total (m : V → ℕ) :
    (∑ v, (dotMate ∘ m) v) + dotTally m 2 = (∑ v, m v) + dotTally m 1 := by
  have k (x : V) :
      (dotMate ∘ m) x + (if m x = 2 then 1 else 0) =
        m x + (if m x = 1 then 1 else 0) := by
    simp only [Function.comp_apply,dotMate]
    split_ifs <;> omega
  have e := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => k x)
  simpa only [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id,dotTally] using! e
end Frontier

end Xinghan.Plane
