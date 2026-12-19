import Histogram
import JointRowsTransfer

namespace Xinghan.Spectrum
open Finset Xinghan.Uniform

/-- The only exceptional centers that can have low energy must consume
a quantified portion of the incidence error. -/
noncomputable def err (N j : ℕ) (T : Finset ℕ) (g : ℕ → ℝ) :=
  ∑ q ∈ primePool N, defect N j T g q

noncomputable def loss (N j : ℕ) (T : Finset ℕ) (g : ℕ → ℝ) :=
  risk (primePool N) g (defect N j T g)

def low (N j : ℕ) (b : ℝ) := ∃ w, allowed N w ∧
  (energy N (activeRows N j) w : ℝ) < b

theorem incident_loss {N j : ℕ} {T : Finset ℕ} {g : ℕ → ℝ}
    (ht : pack N j T) (hk : ∀ p ∈ T, (label N p).card = 2)
    (hg : ∀ q ∈ primePool N, 0 ≤ g q)
    (hz : ∀ q ∈ primePool N, g q = 0 → load N T q = 0)
    (w : ℕ →₀ ℚ) (hw : allowed N w) :
    3 * (∑ q ∈ primePool N, g q) ≤
    24 * (energy N (activeRows N j) w : ℝ) + 4 * loss N j T g := by
  have h := risk_charge (primePool N) g (defect N j T g) hg (by
    intro q hq h
    have a : (0:ℝ) ≤ (load N (solos N j) q : ℝ) := by unfold load; positivity
    unfold defect
    rw [hz q hq h,h,max_eq_left (sub_nonpos.mpr a)]
    norm_num)
  unfold loss
  linarith only [h,histogram ht hk g w hw]

open scoped Classical in
theorem exception_bound (I : Finset ℕ) (j : ℕ) (b : ℝ)
    (T : ℕ → Finset ℕ) (g : ℕ → ℕ → ℝ)
    (ht : ∀ n ∈ I, pack n j (T n))
    (hk : ∀ n ∈ I, ∀ p ∈ T n, (label n p).card = 2)
    (hg : ∀ n ∈ I, ∀ q ∈ primePool n, 0 ≤ g n q)
    (hz : ∀ n ∈ I, ∀ q ∈ primePool n, g n q = 0 → load n (T n) q = 0)
    (hs : ∀ n ∈ I, 12*b ≤ ∑ q ∈ primePool n, g n q) :
    3*b * ((I.filter (fun n => low n j b)).card : ℝ) ≤
      ∑ n ∈ I, loss n j (T n) (g n) := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun n => low n j b) I) ?_)
  · apply sum_le_sum
    intro n h
    obtain ⟨hi,w,hw,he⟩ := mem_filter.mp h
    have u := incident_loss (ht n hi) (hk n hi) (hg n hi) (hz n hi) w hw
    linarith only [u,hs n hi,he]
  · intro n hi _
    exact sum_nonneg fun q hq => div_nonneg (sq_nonneg _) (hg n hi q hq)

theorem transfer {N j : ℕ} {Q T : Finset ℕ} {g : ℕ → ℝ}
    (hQ : JointRows.band N Q) (hT : JointRows.represented N j 2 Q T)
    (hb : err N j T g + 12 ≤ ∑ q ∈ primePool N, g q) :
    ∀ w, allowed N w → 2 ≤ energy N (activeRows N j) w := by
  intro w hw
  have u := JointRows.to_layer hQ (by decide : 2 ≤ 2) hT
  have h := histogram u.1 (fun p hp => (u.2 p hp).2) g w hw
  unfold err at hb
  have hh : 2 ≤ (energy N (activeRows N j) w : ℝ) := by linarith only [h,hb]
  exact_mod_cast hh

end Xinghan.Spectrum
