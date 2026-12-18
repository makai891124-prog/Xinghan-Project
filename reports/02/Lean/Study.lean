import Intervene
import Resolution
import Hierarchy
import AnnulusCost
import Meter
import Braid

namespace Synthesis
open Color

/-- At a trivalent vertex, with vacuum excluded, fusion to zero is
equivalent to using each of the three nonzero charges exactly once. -/
theorem junction : ∀ a b c : Pair, a ≠ z → b ≠ z → c ≠ z →
    (plus (plus a b) c = z ↔ a ≠ b ∧ b ≠ c ∧ c ≠ a) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-- The incidence and Euler hypotheses are inputs, not consequences
of a Hamiltonian or of the binary alphabet. -/
theorem curvature (V E F chi : Int) (tri : 3 * F = 2 * E) (eu : V - E + F = chi) :
    6 * V - 2 * E = 6 * chi := by omega

theorem defects (n5 n6 n7 E F : Int) (tri : 3*F = 2*E)
    (eu : n5 + n6 + n7 - E + F = 2)
    (deg : 5*n5 + 6*n6 + 7*n7 = 2*E) : n5 - n7 = 12 := by omega

/-- A length-two path, with two fixed boundary colors. -/
def weight (x y : Fin 4) : Nat :=
  (List.finRange 4).countP (fun t => t != x && t != y)

theorem boundary : ∀ x y : Fin 4, weight x y = if x = y then 3 else 2 := by decide
end Synthesis



