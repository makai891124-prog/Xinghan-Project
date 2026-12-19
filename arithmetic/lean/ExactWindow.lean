import ExactFive
open Finset
namespace Xinghan.Center23460
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

def cols : Finset ℕ := {1,7,11,13,19,77,91,133,143}

def Allowed (d : ℕ) := d*d ≤ 23460 ∧ Squarefree d ∧
    ∀ q ∈ d.primeFactors, q^3 ≤ 23460

def Legal (w : ℕ → ℝ) := w 1 = 1 ∧ ∀ d, w d ≠ 0 → Allowed d

theorem small_test (q : ℕ) (h : q ≤ 28) (hg : q.gcd 23460 = 1) : q ∣ 19019 := by
  have k : ∀ x ∈ List.range 29, Nat.gcd x 23460 = 1 → x ∣ 19019 := by decide +kernel
  exact k q (List.mem_range.mpr (by omega)) hg

theorem recover {p d : ℕ} (lo : 7820 ≤ p) (hi : p ≤ 15640) (pr : p.Prime)
    (ok : Allowed d) (dv : d ∣ 23460-p) : d ∈ cols ∧ d ∣ tag p := by
  obtain ⟨b,sf,hq⟩ := ok
  have e : d ∣ 19019 := by
    rw [← Nat.prod_primeFactors_of_squarefree sf, Nat.prod_primeFactors_dvd_iff (by decide : (19019:ℕ) ≠ 0)]
    intro q h
    have qpr := Nat.prime_of_mem_primeFactors h
    have qb : q ≤ 28 := by
      by_contra! hr
      have := Nat.pow_le_pow_left (show 29 ≤ q by omega) 3
      specialize hq q h
      omega
    have nq : ¬ q ∣ 23460 := by
      intro he
      have dp : q ∣ p := by
        rw [show p = 23460 - (23460 - p) by omega]
        exact Nat.dvd_sub he (dvd_trans (Nat.dvd_of_mem_primeFactors h) dv)
      have := pr.eq_one_or_self_of_dvd q dp
      have := qpr.two_le
      omega
    exact Nat.mem_primeFactors.mpr ⟨qpr, small_test q qb (qpr.coprime_iff_not_dvd.mpr nq),by decide⟩
  have bd : d < 154 := by
    by_contra! hr
    have := Nat.mul_le_mul hr hr
    omega
  have k : ∀ x ∈ List.range 154, x ∣ 19019 → x ∈ cols := by decide +kernel
  exact ⟨k d (List.mem_range.mpr bd) e,Nat.dvd_gcd dv e⟩

theorem row {p : ℕ} (lo : 7820 ≤ p) (hi : p ≤ 15640) (pr : p.Prime)
    {w : ℕ → ℝ} (hw : Legal w) :
    ∑ d ∈ (23460-p).divisors, w d = read w (tag p) := by
  have inc : cols.filter (· ∣ tag p) ⊆ (23460-p).divisors := by
    intro x hx
    exact Nat.mem_divisors.mpr ⟨dvd_trans (mem_filter.mp hx).2 (Nat.gcd_dvd_left _ _),by omega⟩
  have z : ∀ x ∈ (23460-p).divisors, x ∉ cols.filter (· ∣ tag p) → w x = 0 := by
    intro x hx h
    by_contra ne
    exact h (mem_filter.mpr (recover lo hi pr (hw.2 x ne) (Nat.mem_divisors.mp hx).1))
  rw [← sum_subset inc z, sum_filter]
  simp [cols,read,hw.1]
  <;> ring

theorem opt_legal : Legal opt := by
  refine ⟨by norm_num [opt],?_⟩
  have good : ∀ d ∈ ([1,7,11,13,19,77,91,133,143] : List ℕ), d*d ≤ 23460 ∧ Squarefree d ∧
      ∀ q ∈ d.primeFactors, q^3 ≤ 23460 := by decide +kernel
  intro d ne
  apply good
  by_contra bad
  simp at bad
  simp [opt,bad] at ne

def actual (w : ℕ → ℝ) := (((List.range' 7820 7821).filter
  (fun p => tag p != 1 && decide (Nat.Prime p))).map
    (fun p => (∑ d ∈ (23460-p).divisors, w d)^2)).sum

theorem reduction {w : ℕ → ℝ} (hw : Legal w) : actual w = energy w := by
  unfold actual energy active
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  simp only [List.mem_filter,List.mem_range'_1,Bool.and_eq_true,decide_eq_true_eq] at hp
  simp only [Function.comp_apply,row (by omega : 7820 ≤ p) (by omega) hp.2.2 hw]

theorem sharp : (∀ w, Legal w → 411360/99703 ≤ actual w) ∧
    (∃ w, Legal w ∧ actual w = 411360/99703) := by
  refine ⟨fun w h => ?_, opt, opt_legal, (reduction opt_legal).trans optimum⟩
  rw [reduction h]
  exact lower w
end
end Xinghan.Center23460
