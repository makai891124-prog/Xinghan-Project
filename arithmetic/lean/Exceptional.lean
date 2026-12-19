import Mathlib
namespace Xinghan.Exceptional
open Finset
variable {α β : Type*}

/-- Dyadic blocks or secondary moduli can be reused across several windows.
The inner square still pays for each marked instance. -/
theorem marked_sq (I : Finset α) (Q : Finset β) (R : α → β → ℝ)
    (B : ℝ) (h : ∑ m ∈ Q, ∑ n ∈ I, R n m ^ 2 ≤ B) :
    (∑ n ∈ I, (∑ m ∈ Q, |R n m|)^2) ≤ Q.card * B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (Q.card:ℝ)))
  rw [sum_comm (s:=Q),mul_sum]
  refine sum_le_sum fun i hi => ?_
  have t := sum_mul_sq_le_sq_mul_sq Q (fun _ => (1:ℝ)) (fun m => |R i m|)
  simpa [sq_abs] using t

/-- Every low-energy window is charged at full strength to the large-conductor
part. Both analytic premises remain explicit. -/
theorem exceptional (I : Finset α) (Q : Finset β) (R : α → β → ℝ)
    (E S : α → ℝ) (b B : ℝ) (hb : 0 < b)
    (hs : ∀ i ∈ I, S i ≤ b) (he : ∀ i ∈ I, 3*b ≤ E i + S i + ∑ m ∈ Q, |R i m|)
    (h : ∑ m ∈ Q, ∑ n ∈ I, R n m ^ 2 ≤ B) :
    ((I.filter (fun i => E i < b)).card:ℝ) ≤ Q.card * B / b^2 := by
  rw [le_div_iff₀ (by positivity : 0 < b^2)]
  refine le_trans ?_ (marked_sq I Q R B h)
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun i => E i < b) I)
    (fun n _ _ => sq_nonneg (∑ m ∈ Q, |R n m|)))
  apply sum_le_sum
  intro i hi
  obtain ⟨h1,h2⟩ := mem_filter.mp hi
  exact pow_le_pow_left₀ hb.le (by linarith [he i h1,hs i h1]) 2

/-- The (m phi(m)) denominator permits summing over all multiples first. -/
theorem multiples (d k : ℕ) (hc : d.Coprime k) :
    1 / (((d*k:ℕ):ℝ) * (Nat.totient (d*k):ℝ)) ≤
    (1 / ((d:ℝ) * Nat.totient d)) * (1 / ((k:ℝ)*Nat.totient k)) := by
  rw [Nat.totient_mul hc, Nat.cast_mul, Nat.cast_mul, one_div,one_div,one_div,← mul_inv]
  exact le_of_eq (congrArg Inv.inv (by ring))

end Xinghan.Exceptional
