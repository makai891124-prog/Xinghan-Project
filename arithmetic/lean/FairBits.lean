import Mathlib
namespace Xinghan.FairBits
open Finset Filter
set_option maxHeartbeats 1400000

def Model (m : ℕ) (p : ℝ) : Prop :=
  ∃ f : Fin m → ℝ, (∀ i, 0 ≤ f i) ∧ (∑ i, f i) = m ∧ (∑ i, (f i)^2) = m*p

theorem cap (m : ℕ) (p : ℝ) (hm : 0 < m) (h : Model m p) : p ≤ m := by
  obtain ⟨f,hf,hs,ht⟩ := h
  have hh : (∑ i, (f i)^2) ≤ ∑ i, f i * (m:ℝ) := by
    refine sum_le_sum fun i _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hs ▸ single_le_sum
      (s := univ) (f := f) (fun j _ => hf j) (mem_univ i)) (hf i)
  rw [ht,← sum_mul,hs] at hh
  exact le_of_mul_le_mul_left hh (by exact_mod_cast hm : 0 < (m:ℝ))

theorem realize (m : ℕ) (p : ℝ) (hp : 1 ≤ p) (h : p ≤ m) : Model m p := by
  cases m with
  | zero => norm_num at h; linarith
  | succ m =>
    push_cast at h
    have he : 0 ≤ p-1 := by linarith
    let t := Real.sqrt ((p-1)/m)
    have hsq : t^2 = (p-1)/m := Real.sq_sqrt (by positivity)
    have h0 : 0 ≤ t := Real.sqrt_nonneg _
    have hu : t ≤ 1 := by
      have : (p-1)/(m:ℝ) ≤ 1 := by
        by_cases g : m = 0
        · simp [g]
        rw [div_le_iff₀ (by positivity : (0:ℝ) < m)]
        linarith
      nlinarith
    have hh : (m:ℝ)*t^2 = p-1 := by
      rw [hsq]
      by_cases g : m = 0
      · rw [g] at h ⊢
        norm_num at h ⊢
        linarith
      field_simp
    let f : Fin (m+1) → ℝ := Fin.cons (1+(m:ℝ)*t) (fun _ : Fin m => 1-t)
    refine ⟨f,?_,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [f,Fin.cons_zero]
        positivity
      · simp only [f,Fin.cons_succ]
        linarith
    · rw [Fin.sum_univ_succ]
      simp [f]
      ring
    · rw [Fin.sum_univ_succ]
      simp [f]
      linear_combination ((m:ℝ)+1)*hh

theorem minimum (k p : ℕ) (hp : 1 ≤ p) :
    Model (2^k) p ↔ Nat.clog 2 p ≤ k := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  exact ⟨fun h => by exact_mod_cast cap (2^k) p (by positivity) h,
    fun h => realize _ _ (by exact_mod_cast hp) (by exact_mod_cast h)⟩

theorem ceiling (x : ℕ) (hx : 1 < x) :
    Real.log x ≤ (Nat.clog 2 x:ℝ) * Real.log 2 ∧
    (Nat.clog 2 x:ℝ)*Real.log 2 < Real.log x + Real.log 2 := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) x
  have g : 2 ^ Nat.clog 2 x < x*2 := by
    have a := Nat.pow_pred_clog_lt_self 2 hx
    have b := Nat.clog_pos (by decide : 1 < 2) hx
    have c := Nat.mul_lt_mul_of_pos_right a (by decide : 0 < 2)
    rw [← pow_succ,show (Nat.clog 2 x).pred + 1 = Nat.clog 2 x by exact Nat.succ_pred_eq_of_pos b] at c
    exact c
  have H := Real.log_le_log (by positivity : (0:ℝ)<x)
    (by exact_mod_cast h : (x:ℝ) ≤ (2:ℝ)^Nat.clog 2 x)
  have G := Real.log_lt_log (by positivity : (0:ℝ)<2^Nat.clog 2 x)
    (by exact_mod_cast g : (2:ℝ)^Nat.clog 2 x < (x:ℝ)*2)
  rw [Real.log_pow] at H G
  rw [Real.log_mul (by positivity) (by norm_num)] at G
  exact ⟨H,G⟩

theorem rate (p : ℕ) (hp : 1 < p) :
    Tendsto (fun n : ℕ => (Nat.clog 2 (p^n) : ℝ)/n)
      atTop (nhds (Real.log p /Real.log 2)) := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have l := tendsto_const_nhds (x := Real.log p / Real.log 2) (f := atTop (α := ℕ))
  have u : Tendsto (fun n : ℕ => Real.log p / Real.log 2 + 1/(n:ℝ)) atTop
      (nhds (Real.log p /Real.log 2)) := by
    simpa only [add_zero] using l.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
      tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have a := (ceiling (p^n) (one_lt_pow₀ hp hn.ne')).1
    rw [Nat.cast_pow,Real.log_pow] at a
    change Real.log p / Real.log 2 ≤ _ / (n:ℝ)
    rw [div_le_div_iff₀ h2 (by positivity),mul_comm (Real.log p)]
    exact a
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have a := (ceiling (p^n) (one_lt_pow₀ hp hn.ne')).2
    rw [Nat.cast_pow,Real.log_pow] at a
    change _ / (n:ℝ) ≤ Real.log p / Real.log 2 + 1/(n:ℝ)
    field_simp
    linarith
end Xinghan.FairBits