import CycleLoad
namespace Xinghan.CycleLoad
open Parity Mixed Finset

def family (N j : ℕ) : Prop :=
  ∃ (I : Finset ℕ) (D : ℕ → Pattern) (R : Finset Pattern) (a : ℕ → ℚ)
    (F K C : ℚ),
    (∀ p ∈ activeRows N j, a p ≤ 1) ∧ 0 < K ∧ 0 < C ∧
    (∀ i ∈ I, (D i).Nonempty ∧ N < (∏ q ∈ D i, q)^2) ∧
    (∀ i ∈ I, faces (D i) ⊆ R) ∧
    (∀ i ∈ I, ((faces (D i)).card : ℚ) ≤ K) ∧
    (∀ A ∈ R, (visits I D A : ℚ) ≤
      C * (if F ≤ hist N j a A then hist N j a A else 0)) ∧
    K * C * 2 ≤ (I.card : ℚ)

theorem family_bound {N j : ℕ} (h : family N j) (w : ℕ →₀ ℚ)
    (hw : allowed N w) : 2 ≤ energy N (activeRows N j) w := by
  obtain ⟨I,D,R,a,F,K,C,ha,hK,hC,hd,hs,hk,hc,hb⟩ := h
  have hf := gate hw hK.le hd hs hk hc
  have hcmp := compare R F hw ha
  exact (le_of_mul_le_mul_left (hb.trans hf) (mul_pos hK hC)).trans hcmp

/-- A sufficient condition for a refutation, with the analytic assumption visible. -/
theorem freeze (j K : ℕ) (hj : 3 ≤ j)
    (h : ∀ m : ℕ, 2 < m → K ≤ 2*m → j^3 < 2*m → 4 ∣ 2*m →
       Real.exp 10 < ((2*m:ℕ):ℝ) → LocalGRH (2*m) → shortFalls m j → family (2*m) j) :
    ¬ Prepared := by
  rw [jointReduction]
  intro hp
  obtain ⟨m, hm, hk, hn, hd, he, hg, hu, hr⟩ := hp j hj K
  have ho := (complete (2*m) j (by omega)).mpr
    (family_bound (h m hm hk hn hd he hg hu))
  exact (obstruction_iff _ _ (by omega)).mp ho hr

/-- A single floor with no sharing between different cubes. -/
theorem one {N j : ℕ} {D : Pattern} (h : D.Nonempty)
    (hb : N < (∏ q ∈ D, q)^2)
    (counts : ∀ A ∈ faces D, (2:ℚ)*((faces D).card : ℚ) ≤ hist N j (fun _ => 1) A) :
    ∀ w, allowed N w → 2 ≤ energy N (activeRows N j) w := by
  intro w hw
  have hh := all_faces hw h hb
  have hcmp := compare (j:=j) (faces D) 0 hw (a:=fun _ => 1) (fun _ _ => le_rfl)
  refine le_trans ?_ hcmp
  unfold gated
  calc
    _ ≤ 2*((faces D).card : ℚ) * ∑ A ∈ faces D, (readout w A)^2 := by linarith
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun A hA => ?_
      have ht := counts A hA
      rw [ite_eq_left (show 0 ≤ hist N j (fun _ => 1) A from le_trans (by positivity) ht)]
      exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)

end Xinghan.CycleLoad
