import TypicalFull

/-! Two explicit memory protocols. A retained register can multiply the
alphabet only when its content and the compensator must be simultaneously
recoverable and all combinations are required. No arbitrary predictor is
identified with an independent register. -/
open Seventh.Path Filter Topology
noncomputable section
namespace Ninth.Typical

variable {p P Q v δ R b : ℝ}

theorem retained_register (hQ : 0 < Q) (hP : Q ≤ P) (hv : 1 ≤ v)
    (hp : 0 < p) (hP' : p < 1) (hd : 0 < δ) (hD : δ < 1)
    {M : ℕ → ℝ} (hm : ∀ n, 0 ≤ M n)
    (hM : Tendsto (fun n : ℕ => M n ^ (1/((n:ℝ)+1))) atTop (𝓝 R)) :
    Tendsto (fun n : ℕ => (M n * optimum P Q v p δ n) ^ (1/((n:ℝ)+1))) atTop
      (𝓝 (R * Real.sqrt (P*Q))) := by
  apply (hM.mul (root_limit hQ hP hv hp hP' hd hD)).congr'
  filter_upwards with m
  have k : 0 < optimum P Q v p δ m := cap_pos hQ hP hv _
  rw [Real.mul_rpow (hm m) k.le]

theorem record_all (hQ : 0 < Q) (hP : Q ≤ P) (hv : 1 ≤ v)
    (hp : 0 < p) (hP' : p < 1) (hd : 0 < δ) (hD : δ < 1) (hb : 0 ≤ b) :
    Tendsto (fun n : ℕ => (b^(n+1) * optimum P Q v p δ n) ^ (1/((n:ℝ)+1))) atTop
      (𝓝 (b * Real.sqrt (P*Q))) := by
  apply retained_register hQ hP hv hp hP' hd hD (M := fun n => b^(n+1))
    (fun _ => pow_nonneg hb _)
  apply tendsto_const_nhds.congr'
  filter_upwards with m
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_add,Nat.cast_one,one_div,
    Real.pow_rpow_inv_natCast hb (by omega)]

theorem record_counters (hQ : 0 < Q) (hP : Q ≤ P) (hv : 1 ≤ v)
    (hp : 0 < p) (hP' : p < 1) (hd : 0 < δ) (hD : δ < 1) (d : ℕ) :
    Tendsto (fun n : ℕ => (((n:ℝ)+2)^d * optimum P Q v p δ n) ^ (1/((n:ℝ)+1))) atTop
      (𝓝 (Real.sqrt (P*Q))) := by
  have aux : Tendsto (fun m : ℕ => (((m:ℝ)+2)^d) ^ (1/((m:ℝ)+1))) atTop (𝓝 1) := by
    have h : Tendsto (fun m : ℕ => (m:ℝ)+2) atTop atTop :=
      tendsto_atTop_mono (f := fun m : ℕ => (m:ℝ)) (fun _ => by linarith) tendsto_natCast_atTop_atTop
    have f := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp h
    have e := (f.const_mul (d:ℝ)).rexp
    rw [mul_zero,Real.exp_zero] at e
    apply e.congr'
    filter_upwards with m
    simp only [Function.comp_apply,pow_one,one_mul]
    rw [Real.rpow_def_of_pos (by positivity : 0 < ((m:ℝ)+2)^d), Real.log_pow]
    rw [show (m:ℝ)+2+ -1 = m+1 by ring]
    congr 1
    ring
  simpa only [one_mul] using retained_register hQ hP hv hp hP' hd hD
    (M := fun n : ℕ => ((n:ℝ)+2)^d) (fun _ => by positivity) aux

/-- If the independent side register has b slots per positive step, and these
slots are reserved through the end of the block, the largest required register
has b^h states. This is a rectangular, simultaneously decodable product. -/
def charged (P Q v b : ℝ) {n : ℕ} (s : Finset (Word n)) := b^(hi s) * cap P Q v s

theorem charged_eq (P Q v b : ℝ) {n : ℕ} (s : Finset (Word n)) :
    charged P Q v b s = cap (b*P) Q v s := by
  rw [charged,cap,cap,mul_pow]
  ring

theorem charged_min (P Q v b p : ℝ) (hd : 0 ≤ δ) (n : ℕ) :
    IsLeast {c : ℝ | ∃ s : Finset (Word n), 1 - δ ≤ mass p s ∧ c = charged P Q v b s}
      (optimum (b*P) Q v p δ n) := by
  obtain ⟨hs,h⟩ := optimum_spec (b*P) Q v p hd n
  refine ⟨⟨_, hs, (charged_eq _ _ _ _ _).symm⟩,?_⟩
  rintro c ⟨s,ht,rfl⟩
  rw [charged_eq]
  exact h s ht

theorem positive_records (hQ : 0 < Q) (hP : Q ≤ P) (hv : 1 ≤ v)
    (hp : 0 < p) (hP' : p < 1) (hd : 0 < δ) (hD : δ < 1) (hb : 1 ≤ b) :
    Tendsto (fun n : ℕ => optimum (b*P) Q v p δ n ^ (1/((n:ℝ)+1))) atTop
      (𝓝 (Real.sqrt b * Real.sqrt (P*Q))) := by
  have e : Q ≤ b*P := hP.trans (le_mul_of_one_le_left (hQ.trans_le hP).le hb)
  rw [← Real.sqrt_mul (zero_le_one.trans hb),← mul_assoc]
  exact root_limit hQ e hv hp hP' hd hD

end Ninth.Typical
