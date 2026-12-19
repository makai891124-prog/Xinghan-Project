import Mathlib
open Finset
namespace Xinghan.CutSeven
noncomputable section
set_option maxHeartbeats 900000
variable {ι κ : Type} [DecidableEq ι]
def coin (x : ℝ) := min 1 (4 * x^2)
theorem range_coin (x : ℝ) : 0 ≤ coin x ∧ coin x ≤ 1 :=
  ⟨le_min zero_le_one (by positivity),min_le_left _ _⟩

theorem edge (x y : ℝ) :
    (1-coin x)*(1-coin y) ≤ 4*(x+y-1)^2 := by
  by_cases hx : 1 ≤ 4*x^2
  · rw [coin,min_eq_left hx,sub_self,zero_mul]
    positivity
  by_cases hy : 1 ≤ 4*y^2
  · rw [show coin y = 1 from min_eq_left hy,sub_self,mul_zero]
    positivity
  rw [coin,coin,min_eq_right (le_of_not_ge hx),min_eq_right (le_of_not_ge hy)]
  have hn : 0 ≤ 1 - 2*x^2 - 2*y^2 := by linarith
  have h : 1 - 2*x^2 - 2*y^2 ≤ 2*(1-x-y) := by
    nlinarith [sq_nonneg (2*x-1),sq_nonneg (2*y-1)]
  have h2 := pow_le_pow_left₀ hn h 2
  nlinarith only [h2,sq_nonneg (x^2-y^2)]

variable (A : Finset ι) (B : Finset κ) (L R : κ → ι)
  (a : ι → ℝ) (b : κ → ℝ)
def fee (q : ι → ℝ) :=
  (∑ i ∈ A, a i * q i) + ∑ j ∈ B, b j * ((1-q (L j))*(1-q (R j)))

theorem affine (hd : ∀ j ∈ B, L j ≠ R j) (q : ι → ℝ) (i : ι) :
    fee A B L R a b q =
      (1-q i)*fee A B L R a b (Function.update q i 0) +
       q i*fee A B L R a b (Function.update q i 1) := by
  unfold fee
  simp only [mul_add,mul_sum]
  rw [add_add_add_comm,← sum_add_distrib,← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    by_cases h : j = i <;> simp [h] <;> ring
  · refine sum_congr rfl fun j hj => ?_
    by_cases h : L j = i
    · have k : R j ≠ i := fun g => hd j hj (h.trans g.symm)
      simp [h,k]
      ring
    · by_cases k : R j = i <;> simp [h,k] <;> ring

theorem round_step (hd : ∀ j ∈ B, L j ≠ R j) (q : ι → ℝ) (i : ι)
    (h : 0 ≤ q i ∧ q i ≤ 1) :
    ∃ t : ℝ, (t = 0 ∨ t = 1) ∧
      fee A B L R a b (Function.update q i t) ≤ fee A B L R a b q := by
  have e := affine A B L R a b hd q i
  rcases le_total (fee A B L R a b (Function.update q i 0))
    (fee A B L R a b (Function.update q i 1)) with g|g
  · exact ⟨0,Or.inl rfl,by nlinarith only [e, mul_le_mul_of_nonneg_left g h.1]⟩
  · exact ⟨1,Or.inr rfl,by
      nlinarith only [e, mul_le_mul_of_nonneg_left g (sub_nonneg.mpr h.2)]⟩

theorem round_all (hd : ∀ j ∈ B, L j ≠ R j) (S : Finset ι) (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    ∃ u : ι → ℝ, (∀ i ∈ S, u i = 0 ∨ u i = 1) ∧
      fee A B L R a b u ≤ fee A B L R a b q ∧
      ∀ i ∉ S, u i = q i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨q,by simp,le_rfl,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨v,hv,hc,he⟩ := ih
    obtain ⟨t,ht,hu⟩ := round_step A B L R a b hd v i (by rw [he i hi]; exact hq i)
    refine ⟨Function.update v i t,?_,hu.trans hc,?_⟩
    · intro j hj
      by_cases h : j = i
      · simpa [h] using ht
      · simpa [h] using hv j ((mem_insert.mp hj).resolve_left h)
    · intro j hj
      simp only [mem_insert,not_or] at hj
      rw [Function.update_of_ne hj.1,he j hj.2]

theorem seven (hd : ∀ j ∈ B, L j ≠ R j)
    (ha : ∀ i ∈ A, 0 ≤ a i) (hb : ∀ j ∈ B, 0 ≤ b j)
    (x : ι → ℝ)
    (he : (∑ i ∈ A, a i*(x i)^2) +
      ∑ j ∈ B, b j*(x (L j)+x (R j)-1)^2 < 2) :
    ∃ u : ι → ℝ, (∀ i ∈ A ∪ B.image L ∪ B.image R, u i=0 ∨ u i=1) ∧
      fee A B L R a b u < 8 := by
  obtain ⟨u,hu,hf,_⟩ := round_all A B L R a b hd (A ∪ B.image L ∪ B.image R)
    (fun i => coin (x i)) (fun i => range_coin _)
  refine ⟨u,hu,lt_of_le_of_lt hf ?_⟩
  have hh := mul_lt_mul_of_pos_left he (show (0:ℝ) < 4 by norm_num)
  rw [mul_add,mul_sum,mul_sum] at hh
  have h1 : (∑ i ∈ A, a i * coin (x i)) ≤ ∑ i ∈ A, 4*(a i*(x i)^2) := by
    refine sum_le_sum fun i hi => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (ha i hi)
  have h2 : (∑ j ∈ B, b j * ((1-coin (x (L j)))*(1-coin (x (R j))))) ≤
      ∑ j ∈ B, 4*(b j*(x (L j)+x (R j)-1)^2) := by
    refine sum_le_sum fun j hj => ?_
    rw [mul_left_comm 4]
    exact mul_le_mul_of_nonneg_left (edge _ _) (hb j hj)
  exact lt_of_le_of_lt (add_le_add h1 h2) (by linarith only [hh])
end
end Xinghan.CutSeven
