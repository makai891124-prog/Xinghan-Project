import Mathlib

namespace Xinghan.GridReuse
open Finset

variable {ι δ : Type*} [DecidableEq ι]

def mass (I : Finset ι) (G : δ → Finset ι) (w : ι → ℝ) (d : δ) : ℝ :=
  ∑ i ∈ I, if i ∈ G d then w i else 0

def charge (G : δ → Finset ι) (near : δ → ι → Finset ι)
    (w : ι → ℝ) (d : δ) (i j : ι) : ℝ :=
  if i ∈ G d ∧ j ∈ G d ∧ j ∉ near d i then w i * w j else 0

theorem one_row (I : Finset ι) (G : δ → Finset ι) (near : δ → ι → Finset ι)
    (w : ι → ℝ) (d : δ) (K : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hw : ∀ i ∈ I, 0 ≤ w i ∧ w i ≤ ρ)
    (hk : ∀ i ∈ I, i ∈ G d → (I ∩ G d ∩ near d i).card ≤ K) :
    (mass I G w d)^2 ≤ mass I G w d * (K * ρ) +
      ∑ i ∈ I, ∑ j ∈ I, charge G near w d i j := by
  unfold mass
  rw [sq, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  by_cases h : i ∈ G d
  · rw [ite_eq_left h]
    have m : (∑ j ∈ I ∩ G d ∩ near d i, w j) ≤ K * ρ := by
      calc
        _ ≤ ∑ _j ∈ I ∩ G d ∩ near d i, ρ :=
          sum_le_sum fun j hj => (hw j (mem_inter.mp (mem_inter.mp hj).1).1).2
        _ = ((I ∩ G d ∩ near d i).card : ℝ) * ρ := by rw [sum_const,nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk i hi h) hρ
    apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left m (hw i hi).1) _)
    rw [show I ∩ G d ∩ near d i = I.filter (fun j => j ∈ G d ∧ j ∈ near d i) by
      ext j; simp, sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
    apply le_of_eq
    refine sum_congr rfl fun j hj => ?_
    by_cases a : j ∈ G d <;> by_cases b : j ∈ near d i <;> simp [charge,h,a,b]
  · simp [charge,h]

theorem grid_bound (Q : Finset δ) (I : Finset ι) (G : δ → Finset ι)
    (near : δ → ι → Finset ι) (w : ι → ℝ) (K B : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hw : ∀ i ∈ I, 0 ≤ w i ∧ w i ≤ ρ)
    (hk : ∀ d ∈ Q, ∀ i ∈ I, i ∈ G d → (I ∩ G d ∩ near d i).card ≤ K)
    (hb : ∀ i ∈ I, ∀ j ∈ I,
       (Q.filter fun d => i ∈ G d ∧ j ∈ G d ∧ j ∉ near d i).card ≤ B) :
    (∑ d ∈ Q, mass I G w d)^2 ≤ (Q.card : ℝ) *
      ((∑ d ∈ Q, mass I G w d) * (K * ρ) + B * (∑ i ∈ I, w i)^2) := by
  have hcs := sum_mul_sq_le_sq_mul_sq Q (fun _ => (1:ℝ)) (mass I G w)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  apply hcs.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans (sum_le_sum fun d hd => one_row I G near w d K ρ hρ hw (hk d hd)) ?_
  rw [sum_add_distrib, ← sum_mul, sum_comm]
  apply add_le_add_right
  rw [sq, sum_mul, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_le_sum fun j hj => ?_
  unfold charge
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb i hi j hj)
      (mul_nonneg (hw i hi).1 (hw j hj).1)

theorem rational_spacing {a b c d U : ℕ} (hb : 0 < b) (hd : 0 < d)
    (bu : b ≤ 2*U) (du : d ≤ 2*U) (lt : a*d < c*b) :
    (1:ℝ) ≤ 4 * U^2 * ((c:ℝ)/d - a/b) := by
  have bpos : 0 < (b:ℝ) := by exact_mod_cast hb
  have dpos : 0 < (d:ℝ) := by exact_mod_cast hd
  have h : (a:ℝ)*d+1 ≤ c*b := by exact_mod_cast lt
  have bd : (d:ℝ)*b ≤ 4*(U:ℝ)^2 := by
    calc
      _ ≤ ((2:ℝ)*U)*(2*U) :=
        mul_le_mul (by exact_mod_cast du) (by exact_mod_cast bu) bpos.le (by positivity)
      _ = _ := by ring
  have h1 : 1 ≤ ((d:ℝ)*b) * ((c:ℝ)/d - a/b) := by
    rw [mul_sub]
    field_simp
    nlinarith
  have hg : (0:ℝ) ≤ (c:ℝ)/d - a/b := by
    field_simp
    nlinarith
  exact h1.trans (mul_le_mul_of_nonneg_right bd hg)

theorem quadratic_bound {s d a b m : ℝ}
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (h : s^2 ≤ d * (s*a + b*m^2)) :
    s ≤ 2*d*a + 2*m*Real.sqrt (d*b) := by
  have hp : 0 ≤ 2*m*Real.sqrt (d*b) := by positivity
  by_cases hsmall : s ≤ 2*d*a
  · linarith
  have hs : 0 < s := lt_of_le_of_lt (by positivity) (lt_of_not_ge hsmall)
  have hc : s^2 ≤ 2*(d*b)*m^2 := by
    have h1 := mul_le_mul_of_nonneg_right (lt_of_not_ge hsmall).le hs.le
    nlinarith
  have he : s ≤ 2*m*Real.sqrt (d*b) := by
    have ee : (2*m*Real.sqrt (d*b))^2 = 4*(d*b)*m^2 := by
      rw [mul_pow,Real.sq_sqrt (mul_nonneg hd hb)]
      ring
    nlinarith [sq_nonneg s]
  exact he.trans (le_add_of_nonneg_left (by positivity))

#print axioms grid_bound
#print axioms quadratic_bound
#print axioms rational_spacing
end Xinghan.GridReuse

