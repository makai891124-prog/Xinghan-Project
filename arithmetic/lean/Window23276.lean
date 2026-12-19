import FiveRows
open Finset
namespace Xinghan.Center23276
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

def cols : Finset ℕ := {1,3,5,7,13,15,17,19,21,35,39,51,57,65,85,91,95,105,119,133}

def Allowed (d : ℕ) := d*d ≤ 23276 ∧ Squarefree d ∧
    ∀ q ∈ d.primeFactors, q^3 ≤ 23276

def Legal (w : ℕ → ℝ) := w 1 = 1 ∧ ∀ d, w d ≠ 0 → Allowed d

theorem small_test (q : ℕ) (pr : Nat.Prime q) (h : q ≤ 28) (hg : q.gcd 23276 = 1) : q ∣ 440895 := by
  have k : ∀ x ∈ List.range 29, Nat.Prime x → Nat.gcd x 23276 = 1 → x ∣ 440895 := by decide +kernel
  exact k q (List.mem_range.mpr (by omega)) pr hg

theorem recover {p d : ℕ} (lo : 7759 ≤ p) (hi : p ≤ 15517) (pr : p.Prime)
    (ok : Allowed d) (dv : d ∣ 23276-p) : d ∈ cols ∧ d ∣ tag p := by
  obtain ⟨b,sf,hq⟩ := ok
  have e : d ∣ 440895 := by
    rw [← Nat.prod_primeFactors_of_squarefree sf, Nat.prod_primeFactors_dvd_iff (by decide : (440895:ℕ) ≠ 0)]
    intro q h
    have qpr := Nat.prime_of_mem_primeFactors h
    have qb : q ≤ 28 := by
      by_contra! hr
      have := Nat.pow_le_pow_left (show 29 ≤ q by omega) 3
      specialize hq q h
      omega
    have nq : ¬ q ∣ 23276 := by
      intro he
      have dp : q ∣ p := by
        rw [show p = 23276 - (23276 - p) by omega]
        exact Nat.dvd_sub he (dvd_trans (Nat.dvd_of_mem_primeFactors h) dv)
      have := pr.eq_one_or_self_of_dvd q dp
      have := qpr.two_le
      omega
    exact Nat.mem_primeFactors.mpr ⟨qpr, small_test q qpr qb (qpr.coprime_iff_not_dvd.mpr nq),by decide⟩
  have bd : d < 154 := by
    by_contra! hr
    have := Nat.mul_le_mul hr hr
    omega
  have k : ∀ x ∈ List.range 154, x ∣ 440895 → x ∈ cols := by decide +kernel
  exact ⟨k d (List.mem_range.mpr bd) e,Nat.dvd_gcd dv e⟩

theorem row {p : ℕ} (lo : 7759 ≤ p) (hi : p ≤ 15517) (pr : p.Prime)
    {w : ℕ → ℝ} (hw : Legal w) :
    ∑ d ∈ (23276-p).divisors, w d = read w (tag p) := by
  have inc : cols.filter (· ∣ tag p) ⊆ (23276-p).divisors := by
    intro x hx
    exact Nat.mem_divisors.mpr ⟨dvd_trans (mem_filter.mp hx).2 (Nat.gcd_dvd_left _ _),by omega⟩
  have z : ∀ x ∈ (23276-p).divisors, x ∉ cols.filter (· ∣ tag p) → w x = 0 := by
    intro x hx h
    by_contra ne
    exact h (mem_filter.mpr (recover lo hi pr (hw.2 x ne) (Nat.mem_divisors.mp hx).1))
  rw [← sum_subset inc z, sum_filter]
  simp [cols,read,hw.1]
  ring

theorem opt_legal : Legal opt := by
  refine ⟨by norm_num [opt],?_⟩
  have good : ∀ d ∈ ([1,3,5,7,13,15,17,19,21,35,39,51,57,65,85,91,95,105,119,133] : List ℕ), d*d ≤ 23276 ∧ Squarefree d ∧
      ∀ q ∈ d.primeFactors, q^3 ≤ 23276 := by decide +kernel
  intro d ne
  apply good
  by_contra bad
  simp at bad
  simp [opt,bad] at ne

def actual (w : ℕ → ℝ) := (((List.range' 7759 7759).filter
  (fun p => keep p && decide (Nat.Prime p))).map
    (fun p => (∑ d ∈ (23276-p).divisors, w d)^2)).sum

theorem reduction {w : ℕ → ℝ} (hw : Legal w) : actual w = energy w := by
  unfold actual energy active
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  simp only [List.mem_filter,List.mem_range'_1,Bool.and_eq_true,decide_eq_true_eq] at hp
  simp only [Function.comp_apply,row (by omega : 7759 ≤ p) (by omega) hp.2.2 hw]

theorem sharp : (∀ w, Legal w → 57945123/27507767 ≤ actual w) ∧
    (∃ w, Legal w ∧ actual w = 57945123/27507767) := by
  refine ⟨fun w h => ?_, opt, opt_legal, (reduction opt_legal).trans optimum⟩
  rw [reduction h]
  exact lower w
end
end Xinghan.Center23276

