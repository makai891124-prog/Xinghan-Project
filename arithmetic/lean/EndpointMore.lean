import Mathlib
namespace Xinghan.Endpoint
open Finset
open scoped Classical

variable {α β : Type*}

/-- If an active rough row has small response, a single-prime coefficient
must be negative by at least 1/6. The constant column is separate. -/
theorem singleton_or_cost (S : Finset β) (w : β → ℝ) (h : S.card ≤ 3) :
    (∃ q ∈ S, w q ≤ -1/6) ∨ 1 ≤ 4*(1 + ∑ q ∈ S, w q)^2 := by
  by_cases z : ∃ q ∈ S, w q ≤ -1/6
  · exact Or.inl z
  right
  have a : (∑ q ∈ S, (-1/6 : ℝ)) ≤ ∑ q ∈ S, w q :=
    sum_le_sum fun q hq => le_of_not_gt (fun u => z ⟨q,hq,u.le⟩)
  rw [sum_const,nsmul_eq_mul] at a
  have b : (S.card : ℝ) ≤ 3 := by exact_mod_cast h
  have c : 1/2 ≤ 1 + ∑ q ∈ S, w q := by linarith
  nlinarith only [c]

/-- The finite inequality underlying the bound for rough rows. R contains
only nonempty rows, z counts the others, and load bounds the incidences. -/
theorem singleton_cover (R : Finset α) (Q : Finset β) (S : α → Finset β)
    (w load : β → ℝ) (F : α → ℝ) (z r : ℝ)
    (hr : r ≤ z + R.card)
    (hs : ∀ p ∈ R, (S p).card ≤ 3)
    (hin : ∀ p ∈ R, S p ⊆ Q)
    (hf : ∀ p ∈ R, F p = 1 + ∑ q ∈ S p, w q)
    (hc : ∀ q ∈ Q, w q ≤ -1/6 →
      ((R.filter fun p => q ∈ S p).card : ℝ) ≤ load q) :
    r ≤ z + 4 * (∑ p ∈ R, (F p)^2) +
      ∑ q ∈ Q.filter (fun q => w q ≤ -1/6), load q := by
  let A := Q.filter (fun q => w q ≤ -1/6)
  have a : (R.card : ℝ) ≤ 4 * (∑ p ∈ R, (F p)^2) +
      ∑ q ∈ A, ((R.filter fun p => q ∈ S p).card : ℝ) := by
    have f (q : β) : ((R.filter fun p => q ∈ S p).card : ℝ) =
        ∑ p ∈ R, if q ∈ S p then (1:ℝ) else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    simp_rw [f]
    rw [sum_comm,mul_sum,← sum_add_distrib]
    have g : (R.card : ℝ) = ∑ _p ∈ R, (1:ℝ) := by simp
    rw [g]
    refine sum_le_sum fun p hp => ?_
    rcases singleton_or_cost (S p) w (hs p hp) with ⟨q,hq,hneg⟩|h
    · have hqa : q ∈ A := mem_filter.mpr ⟨hin p hp hq,hneg⟩
      have u := single_le_sum (s:=A) (f:=fun j => if j ∈ S p then (1:ℝ) else 0)
        (fun _ _ => by split <;> norm_num) hqa
      rw [ite_eq_left hq] at u
      exact u.trans (le_add_of_nonneg_left (by positivity))
    · rw [hf p hp]
      exact h.trans (le_add_of_nonneg_right
        (sum_nonneg fun _ _ => by split <;> norm_num))
  have b : (∑ q ∈ A, ((R.filter fun p => q ∈ S p).card : ℝ)) ≤ ∑ q ∈ A, load q :=
    sum_le_sum fun q hq => hc q (mem_filter.mp hq).1 (mem_filter.mp hq).2
  rw [add_assoc]
  exact hr.trans (add_le_add (le_refl _) (a.trans (add_le_add (le_refl _) b)))

end Xinghan.Endpoint
