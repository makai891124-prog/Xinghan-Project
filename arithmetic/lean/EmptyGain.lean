import Mathlib
namespace Xinghan.EmptyGain
open Finset

theorem binary_square {x : ℝ} (h : x=0 ∨ x=1) : x^2=x := by
  rcases h with rfl | rfl <;> norm_num

theorem add_column {X : Type*} (s : Finset X) (f g : X → ℝ)
    (hf : ∀ x ∈ s, f x = 0 ∨ f x = 1)
    (hg : ∀ x ∈ s, g x = 0 ∨ g x = 1) (c : ℝ) :
    (∑ x ∈ s, (f x - c*g x)^2) =
      (∑ x ∈ s, f x) - 2*c*(∑ x ∈ s, f x*g x) + c^2*(∑ x ∈ s, g x) := by
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  rw [sub_sq,mul_pow,binary_square (hf x hx),binary_square (hg x hx)]
  ring

theorem exact_gain {X : Type*} (s : Finset X) (f g : X → ℝ)
    (hf : ∀ x ∈ s, f x = 0 ∨ f x = 1)
    (hg : ∀ x ∈ s, g x = 0 ∨ g x = 1)
    {K R : ℝ} (hk : 0 < K) (hk' : ∑ x ∈ s, g x = K)
    (hr : ∑ x ∈ s, f x*g x = R) :
    (∑ x ∈ s, (f x - (R/K)*g x)^2) = (∑ x ∈ s, f x) - R^2/K := by
  rw [add_column s f g hf hg, hk',hr]
  field_simp
  ring

theorem strict_gain {K R m : ℝ} (hk : 0 < K) (hr : 0 < R) :
    m - R^2/K < m := sub_lt_self _ (by positivity)

theorem hit_one {ι : Type*} [DecidableEq ι] (s a : Finset ι) (q : ι)
    (hs : s ∩ a ≠ ∅) (ha : a = {q}) : q ∈ s := by
  subst a
  by_contra he
  apply hs
  ext z
  simp
  grind
end Xinghan.EmptyGain
