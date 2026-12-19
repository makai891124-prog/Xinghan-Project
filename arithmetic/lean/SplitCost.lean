import Mathlib

namespace Xinghan.Splitting
open Finset
set_option autoImplicit false

theorem faces (a b c d t : ℚ) (ab : a + b = t) (ac : a + c = t)
    (ad : a + d = t) (bc : b + c = t) :
    a = t/2 ∧ b = t/2 ∧ c = t/2 ∧ d = t/2 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem only_three (m a b : ℚ) (h : m ≠ 0) (ha : a+m=0)
    (hb : b+m=0) (hc : a+b+m=0) : False := by
  apply h
  linarith

theorem extra_face (t a b c d e f g : ℚ)
    (cost : 8*t^2+a^2+b^2+c^2+d^2+e^2+f^2+g^2 ≤ 18*t^2)
    (l : a+b+c+d+e = 4*t) (r : f+g = 4*t) : t = 0 := by
  have u := congrArg (fun x : ℚ => x^2) l
  have v := congrArg (fun x : ℚ => x^2) r
  have p : 16*t^2 ≤ 5*(a^2+b^2+c^2+d^2+e^2) := by
    linarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (a-e),
      sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (b-e),sq_nonneg (c-d),
      sq_nonneg (c-e),sq_nonneg (d-e)]
  nlinarith [sq_nonneg (f-g),sq_nonneg t]

theorem split_price (t a b c : ℚ) (total : a + b + c = 4*t) :
    16*t^2 ≤ 3*(a^2+b^2+c^2) := by
  have e := congrArg (fun x : ℚ => x^2) total
  linarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]

theorem equal_pair (t a b : ℚ) (total : a+b=3*t) :
    9*t^2 ≤ 2*(a^2+b^2) := by
  have e := congrArg (fun x : ℚ => x^2) total
  linarith [sq_nonneg (a-b)]

theorem price {α : Type} (I : Finset α) (f c : α → ℚ)
    (balance : ∑ i ∈ I, c i*f i = 6) :
    36 ≤ (∑ i ∈ I, c i^2) * ∑ i ∈ I, f i^2 := by
  have h := sum_mul_sq_le_sq_mul_sq I c f
  rw [balance] at h
  norm_num at h
  exact h

theorem optimum {α : Type} (I : Finset α) (f c : α → ℚ) (t : ℚ)
    (balance : ∑ i ∈ I, c i*f i = 6)
    (h : ∀ i ∈ I, f i=t*c i) :
    ∑ i ∈ I, f i^2 = 6*t := by
  rw [← balance,Finset.sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [h i hi]
  ring

end Xinghan.Splitting
