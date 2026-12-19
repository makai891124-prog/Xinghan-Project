import Mathlib

namespace Xinghan.Selberg
open Finset
variable {α : Type*} [DecidableEq α]
noncomputable section

def alt (w : α → ℝ) (s : Finset α) (t : ℝ) :=
  ∑ d ∈ s.powerset, (-1:ℝ)^d.card * (t - ∑ i ∈ d, w i)^2

theorem step (w : α → ℝ) (s : Finset α) (t : ℝ) {x : α} (hx : x ∉ s) :
    alt w (insert x s) t = alt w s t - alt w s (t-w x) := by
  unfold alt
  rw [sum_powerset_insert hx, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have h : x ∉ d := fun he => hx (mem_powerset.mp hd he)
  rw [sum_insert h,card_insert_of_notMem h,pow_succ]
  ring

theorem lone (w : α → ℝ) (t : ℝ) (x : α) :
    alt w {x} t = 2*t*w x-(w x)^2 := by
  rw [show ({x} : Finset α) = insert x ∅ from rfl,step w ∅ t (notMem_empty x)]
  simp [alt]
  ring

theorem two (w : α → ℝ) (t : ℝ) (x y : α) (hne : x ≠ y) :
    alt w {x,y} t = 2*w x*w y := by
  rw [step w {y} t (by simpa using hne),lone,lone]
  ring

theorem three (w : α → ℝ) (s : Finset α) (t : ℝ) (h : 3 ≤ s.card) :
    alt w s t = 0 := by
  induction s using Finset.induction_on generalizing t with
  | empty => simp at h
  | @insert x s hx ih =>
    rw [card_insert_of_notMem hx] at h
    rw [step w s t hx]
    by_cases e : s.card = 2
    · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp e
      rw [two w t i j hij,two w _ i j hij,sub_self]
    · rw [ih _ (by omega),ih _ (by omega),sub_self]

theorem tail {t u σ : ℝ} (ht : u ≤ t) (hu : t - σ ≤ u) (k : ℕ) :
    |(-1:ℝ)^k * (t-u)^2| ≤ σ^2 := by
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

theorem mirror (u v t : ℝ) :
    2*u*v - (u*(t-u)+v*(t-v)) = (u+v)*(u+v-t) := by ring

end
end Xinghan.Selberg
