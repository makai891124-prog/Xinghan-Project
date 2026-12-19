import FiftyRows
namespace Xinghan.Fifty
open Finset

variable {T P : Type*}

/-- Fractional use of each actual row is limited to one across all tests. -/
theorem share (s : Finset T) (rows : Finset P) (f : P → ℚ)
    (load : T → P → ℚ) (pay : T → ℚ)
    (cap : ∀ p ∈ rows, ∑ t ∈ s, load t p ≤ 1)
    (gain : ∀ t ∈ s, pay t ≤ ∑ p ∈ rows, load t p * f p ^ 2) :
    ∑ t ∈ s, pay t ≤ ∑ p ∈ rows, f p ^ 2 := by
  refine (sum_le_sum gain).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro p hp
  rw [← sum_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (cap p hp)

theorem bank (s : Finset T) (rows : Finset P) (f : P → ℚ)
    (load : T → P → ℚ) (rate : ℚ) (v : T → Fin 9 → ℚ)
    (h : 0 ≤ rate)
    (cap : ∀ p ∈ rows, ∑ t ∈ s, load t p ≤ 1)
    (eq : ∀ t ∈ s, ∑ i, coeff i * v t i = 2)
    (freq : ∀ t ∈ s, rate*(∑ i, (mult i:ℚ) * v t i ^ 2) ≤
      ∑ p ∈ rows, load t p * f p ^ 2) :
    (s.card:ℚ)*(rate*2) ≤ ∑ p ∈ rows, f p ^ 2 := by
  rw [← nsmul_eq_mul,← sum_const]
  apply share s rows f load _ cap
  intro t ht
  apply le_trans _ (freq t ht)
  apply mul_le_mul_of_nonneg_left _ h
  have g := sum_le_sum (s := univ) (fun i _ => scalar i (v t i))
  simp only [sum_sub_distrib,mul_assoc,← mul_sum,eq t ht,← sum_div,← Nat.cast_sum,size] at g
  norm_num at g
  exact g

end Xinghan.Fifty
