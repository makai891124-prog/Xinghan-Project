import AllPrime

namespace Xinghan.InfiniteRows
open PrimeStep PeakDescent Orbit Absorb GapLift TwinGate PrimeRows Late Finset Filter
open scoped Classical
variable {p q r m x y z a b t N B H i : ℕ} {F : ℕ → ℕ}

variable (P : ℕ → ℕ) (A : ℕ → Finset Token)
    (cost : ℕ → ℕ) (b : ℕ → ℝ)

noncomputable def risk (j k : ℕ) :=
  ((((A j).filter fun t => ∃ a ∈ A k, overlaps P j t k a).card:ℝ)) / cost j

noncomputable def reserve (j k : ℕ) :=
  Real.exp ((∑ i ∈ Ico j k, risk P A cost i k) - b k)

theorem reserve_step (pos : ∀ j, 0 < cost j) (j k : ℕ) (d : j < k) :
    ((cost j:ℝ) + (((A j).filter fun t => ∃ a ∈ A k, overlaps P j t k a).card:ℝ)) *
      reserve P A cost b (j+1) k ≤ (cost j:ℝ) * reserve P A cost b j k := by
  have c : (0:ℝ) < cost j := by exact_mod_cast pos j
  have e : Ico j k = insert j (Ico (j+1) k) := by
    ext i
    simp only [mem_insert,mem_Ico]
    omega
  have t : reserve P A cost b j k =
      Real.exp (risk P A cost j k) * reserve P A cost b (j+1) k := by
    unfold reserve
    rw [e,sum_insert (by simp),add_sub_assoc,Real.exp_add]
  rw [t,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (risk P A cost j k)) c.le)
  unfold risk
  rw [mul_add,mul_one,mul_div_cancel₀ _ c.ne',add_comm]
  
/-- Only the cumulative row-overlap estimate is external. -/
noncomputable def makeGame (limit : ℕ → ℕ)
    (good : ∀ i, ∀ t ∈ A i, valid (P i) t)
    (pos : ∀ i, 0 < cost i)
    (size : ∀ i, i+4*limit i+cost i ≤ (A i).card)
    (init : Budget 0 (reserve P A cost b 0))
    (last : ∀ i, 1 < Real.exp (-b i) * 2^(limit i)) : Game Token where
  pool := A
  clash := overlaps P
  cost := cost
  bound := limit
  weight := reserve P A cost b
  pos := pos
  size := size
  hits := hit_four good
  nn := fun _ _ => (Real.exp_pos _).le
  start := init
  diag := by
    intro j
    simpa [reserve] using last j
  step := reserve_step P A cost b pos

end Xinghan.InfiniteRows

