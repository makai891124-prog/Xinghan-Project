import ProbeBound

namespace Xinghan.Hidden
open Finset

variable {a b errA errB cost t η : ℝ}

/-- Early termination must charge one side in its own relative units.
Otherwise the large side A pays for the first t probes. -/
theorem normalized (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (h₁ : 0 ≤ errA) (h₂ : 0 ≤ errB) (hc : 0 ≤ cost)
    (h : (1-η)*a ≤ errA ∨ (1-η)*b ≤ errB ∨ (1-η)*(t*a) ≤ cost) :
    1-η ≤ errA/a + errB/b + cost/(t*a) := by
  have hA := div_nonneg h₁ ha.le
  have hB := div_nonneg h₂ hb.le
  have hp := div_nonneg hc (mul_pos ht ha).le
  rcases h with h|h|h
  · linarith [(le_div_iff₀ ha).mpr h]
  · linarith [(le_div_iff₀ hb).mpr h]
  · linarith [(le_div_iff₀ (mul_pos ht ha)).mpr h]

/-- Weighted finite random seeds. The price on the larger cohort is retained. -/
theorem coupled {ι : Type*} {I : Finset ι} {w A B C : ι → ℝ} {δ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hws : ∑ i ∈ I, w i = 1)
    (h : ∀ i ∈ I, 1-η ≤ A i/a + B i/b + C i/(t*a))
    (hea : ∑ i ∈ I, w i * A i ≤ δ*a) (heb : ∑ i ∈ I, w i * B i ≤ δ*b) :
    (1-η-2*δ)*(t*a) ≤ ∑ i ∈ I, w i * C i := by
  have hs : (∑ i ∈ I, w i * (1-η)) ≤
      ∑ i ∈ I, w i * (A i/a + B i/b + C i/(t*a)) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi)
  rw [← sum_mul,hws,one_mul] at hs
  simp only [mul_add,← mul_div_assoc,sum_add_distrib,
    ← sum_div] at hs
  apply (le_div_iff₀ (mul_pos ht ha)).mp
  linarith [(div_le_iff₀ ha).mpr hea,(div_le_iff₀ hb).mpr heb]

theorem disjoint_reply {x y N : ℕ} (hx : N ≤ 3*x) (hy : 3*(x*y) ≤ 2*N)
    (hp : 0 < x) (hq : 3 ≤ y) : False := by
  nlinarith [Nat.mul_le_mul_left x hq]

end Xinghan.Hidden
