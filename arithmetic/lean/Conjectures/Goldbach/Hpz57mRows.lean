import Mathlib

theorem Conjectures.Goldbach.Hpz57mRows : (by
  classical
  exact
    ∀ (M R : Finset ℕ) (A : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (d : ℝ),
      0 ≤ d → (∀ i ∈ M, (∑ r ∈ R, (A i r)^2) ≤ d) →
      let G := ∑ i ∈ M, ∑ j ∈ M.erase i, (∑ r ∈ R, A i r * A j r)^2
      (∑ i ∈ M, (∑ r ∈ R, A i r * x r)^2) ≤
        (d + Real.sqrt G) * (∑ r ∈ R, (x r)^2)) := by
  classical
  intro M R A x d hd hA G
  let y i := ∑ r ∈ R, A i r * x r
  let S := ∑ i ∈ M, (y i)^2
  let z r := ∑ i ∈ M, y i * A i r
  let C i j := ∑ r ∈ R, A i r * A j r
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have dual (v : ℕ → ℝ) :
      (∑ r ∈ R, z r * v r) = ∑ i ∈ M, y i * ∑ r ∈ R, A i r * v r := by
    simp only [z, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have energy : (∑ r ∈ R, (z r)^2) =
      ∑ i ∈ M, ∑ j ∈ M, C i j * (y i * y j) := by
    simp only [sq]
    rw [dual z]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (∑ r ∈ R, A i r * z r) = ∑ r ∈ R, z r * A i r from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, dual (A i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : (∑ r ∈ R, A j r * A i r) = C i j :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e]
    ring
  -- Apply Cauchy-Schwarz to the ordered pairs off the diagonal.
  have off : (∑ i ∈ M, ∑ j ∈ M.erase i, C i j * (y i * y j)) ≤ Real.sqrt G * S := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq
      (M.sigma (fun i => M.erase i) : Finset (Σ _ : ℕ, ℕ))
      (fun p => C p.1 p.2) (fun p => y p.1 * y p.2)
    simp only [Finset.sum_sigma] at cs
    have hg : 0 ≤ G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hg]
    refine cs.trans (mul_le_mul_of_nonneg_left ?_ hg)
    unfold S
    rw [sq (∑ i ∈ M, (y i)^2), Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    simp only [mul_pow]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i M)
      (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have bound : (∑ r ∈ R, (z r)^2) ≤ (d + Real.sqrt G) * S := by
    rw [energy, add_mul, add_comm (d * S)]
    refine le_trans ?_ (add_le_add_left off (d * S))
    unfold S
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.sum_erase_add M _ hi]
    have e : C i i ≤ d := by simpa only [C, sq] using hA i hi
    rw [← sq (y i)]
    exact add_le_add_right (mul_le_mul_of_nonneg_right e (sq_nonneg _)) _
  change S ≤ _
  have cs := Finset.sum_mul_sq_le_sq_mul_sq R z x
  rw [dual x] at cs
  have e : S^2 ≤ ((d + Real.sqrt G) * S) * (∑ r ∈ R, (x r)^2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ ∑ r ∈ R, (x r)^2))
    simpa only [S, y, sq] using cs
  rcases hS.eq_or_lt with h | h
  · rw [← h]
    positivity
  apply le_of_mul_le_mul_left _ h
  nlinarith only [e]
