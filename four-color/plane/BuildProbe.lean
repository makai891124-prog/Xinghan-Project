import Ladder

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {I R : Type} [Fintype R] {A : R → I → Digit} {order : R → ℕ}
  {y z : R → Digit} {n : ℕ} {l : List I}


lemma early_reading (A : R → I → Digit) (y z : R → Digit) (order : R → ℕ)
    {k : ℕ} {i : I} (hi : starts A order k i)
    (ag : ∀ r, order r ≤ k → y r = z r) :
    dot z (column A i) = dot y (column A i) := by
  unfold dot column
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : order r ≤ k
  · rw [ag r hr]
  · rw [hi r (lt_of_not_ge hr),mul_zero,mul_zero]

lemma ladder_persists (run : Ladder A order y n l)
    (ag : ∀ r, order r < n → y r = z r) : Ladder A order z n l := by
  induction run with
  | base hp top nz => exact .base hp top nz
  | step old hi hj next fi fj nz hd w op ih =>
    apply Ladder.step (ih fun a ha => ag _ (Nat.lt_succ_of_lt ha)) hi hj next fi fj nz hd w
    have agree := fun r h => ag r (Nat.lt_succ_of_le h)
    rw [early_reading _ y _ _ fj agree,early_reading _ y _ _ fi agree,op]

lemma force_next_digit : ∀ a b d u v : Digit, a ≠ 0 → b*d = a →
    (v + (u + v*d)*a*b)*d = -(u + (u + v*d)*a*a) := by
  intro a b d u v ha e
  have unit : ∀ k : Digit, k ≠ 0 → k*k = 1 := by decide
  have hn : ∀ k : Digit, k+k = -k := by decide
  have hh : (u + v*d)*a*a = u + v*d := by rw [mul_assoc,unit _ ha,mul_one]
  rw [add_mul,mul_assoc _ b,e,hh,eq_neg_iff_add_eq_zero]
  calc
    _ = (u + v*d) + ((u + v*d) + (u + v*d)) := by ring
    _ = 0 := by rw [hn (u + v*d),add_neg_cancel]

lemma dot_pulse (a : Digit) (p : R) (u : R → Digit) :
    dot (pulse p a) u = a * u p := by
  unfold dot
  rw [Finset.sum_eq_single p]
  · rw [pulse_on]
  · intro i _ hi
    rw [pulse_off hi,zero_mul]
  · simp

/-- The two incidence coefficients determine the next reading.
    Earlier tests remain true. No row probe is needed as an input
    beyond the initial digit at the first row. -/
theorem add_pair (run : Ladder A order y n l) {p : R} {i j : I} {d : Digit}
    (hi : i ∉ j :: l) (hj : j ∉ l)
    (next : order p = n) (fi : starts A order n i) (fj : starts A order n j)
    (nz : A p i ≠ 0) (hd : d ≠ 0) (w : A p j * d = A p i) :
    ∃ z, (∀ r, order r < n → y r = z r) ∧ Ladder A order z (n+1) (i :: j :: l) := by
  let a := (dot y (column A i) + dot y (column A j) * d) * A p i
  let z := y + pulse p a
  have ag (r : R) (h : order r < n) : y r = z r := by
    have ne : r ≠ p := fun e => Nat.ne_of_lt h ((congrArg order e).trans next)
    simp [z,pulse_off ne]
  refine ⟨z,ag,Ladder.step (ladder_persists run ag) hi hj next fi fj nz hd w ?_⟩
  unfold z
  rw [dot_add_left,dot_add_left,dot_pulse,dot_pulse]
  exact force_next_digit _ _ _ _ _ nz w

end Xinghan.Plane
