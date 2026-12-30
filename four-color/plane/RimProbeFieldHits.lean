import RimProbeFieldRange

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K] [IsDomain K]
variable {i j k : Hue} {f g : V → Hue} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {m : V → ℕ}

variable {b : Hue ≃ K} {a : K}


variable [Fintype V] {p : Fin 5 → V}

variable {L J : List (V × V)} {d : ℕ}

def tripleHit (d : ℕ) : Prop := 0 < d ∧ d % 3 = 0

theorem huePower.hit (b : Hue ≃ K) (d : ℕ) :
    huePower b d = if tripleHit d then 1 else 0 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d < 3
    · have n : ¬ tripleHit d := by unfold tripleHit; omega
      rw [ite_eq_right n,huePower.silent b _ h]
    by_cases g : d = 3
    · subst d
      rw [ite_eq_left (show tripleHit 3 by unfold tripleHit; omega),huePower.three]
    obtain ⟨t,rfl⟩ : ∃ t, d = 4 + t := ⟨d-4,by omega⟩
    have a : tripleHit (4+t) ↔ tripleHit (1+t) := by unfold tripleHit; omega
    rw [huePower.high b,ih (1+t) (by omega),a]

theorem huePower.odd (b : Hue ≃ K) (n : ℕ) :
    (n : K) ≠ 0 ↔ n % 2 = 1 := by
  have a : (n : K) = ((n % 2 : ℕ) : K) := by
    conv => lhs; rw [←Nat.mod_add_div n 2]
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,huePower.two b,zero_mul,add_zero]
  have u : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases u with t | t <;> rw [a,t] <;> simp
end Frontier

end Xinghan.Plane
