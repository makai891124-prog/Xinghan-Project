import Frontier
import Twist

namespace Xinghan.Dilate
open Finset
variable {N : ℕ} [NeZero N]

/-- A row indexed by p has physical complement z=N-p, and its prime
probe is hp mod N. For h=1 this is exactly the frozen central window. -/
def observed (N j : ℕ) [NeZero N] (h : ZMod N) :=
  (range N).filter fun (p : ℕ) =>
    (h*(p:ZMod N)).val ∈ windows N j ∧ N ≤ j*p ∧ j*p ≤ (j-1)*N ∧ small N (N-p) ≠ ∅

theorem actual (j : ℕ) : observed N j 1 = activeRows N j := by
  ext p
  simp only [observed,activeRows,mem_filter,one_mul,mem_range]
  by_cases h : p < N
  · rw [ZMod.val_natCast_of_lt h]
    simp only [windows,mem_filter,mem_range]
    tauto
  · simp [windows,h]

theorem large_prime_tag {j z : ℕ} (hj : j^3 < N) (hz : z.Prime)
    (hl : N ≤ j*z) : small N z = ∅ := by
  have e : N < z^3 := by
    by_contra! ne
    have t : N^3 < N^3 := calc
      _ ≤ (j*z)^3 := Nat.pow_le_pow_left hl _
      _ = j^3*z^3 := by ring
      _ < N*z^3 := Nat.mul_lt_mul_of_pos_right hj (by have := hz.pos;positivity)
      _ ≤ N*N := Nat.mul_le_mul_left _ ne
      _ ≤ N^3 := by rw [pow_succ,pow_two];exact Nat.le_mul_of_pos_right _ (NeZero.pos _)
    exact lt_irrefl _ t
  simp [small,hz.primeFactors,e]

theorem reverse (j : ℕ) (hj : 3 ≤ j) (hn : j^3 < N) : observed N j (-1) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨hm,hw,hl,hu,ha⟩ := mem_filter.mp hp
  have pl := mem_range.mp hm
  have pn : 0 < p := by
    by_contra! h
    rw [show p=0 by omega,mul_zero] at hl
    omega
  have hv : ((-1:ZMod N)*↑p).val = N-p := by
    rw [show (-1:ZMod N)*↑p = ↑(N-p : ℕ) by rw [Nat.cast_sub pl.le]; simp,
      ZMod.val_natCast_of_lt (by omega)]
  rw [hv] at hw
  have u : N ≤ j*(N-p) := by
    have t := Nat.mul_le_mul_right N (show 1 ≤ j by omega)
    rw [one_mul] at t
    rw [Nat.sub_mul,one_mul] at hu
    rw [Nat.mul_sub]
    omega
  exact ha (large_prime_tag hn (mem_filter.mp hw).2.1 u)

theorem reverse_energy (j : ℕ) (hj : 3 ≤ j) (hn : j^3 < N) (w : ℕ →₀ ℚ) :
    energy N (observed N j (-1)) w = 0 := by
  simp [reverse j hj hn,energy]

end Xinghan.Dilate
