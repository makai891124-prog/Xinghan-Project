import Mathlib

namespace Xinghan.OrderedModes
open Matrix Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem sort_min (a b : ι → ℝ) (hm : Monovary a b) (σ : Equiv.Perm ι) :
    ∑ i, (a i-b i)^2 ≤ ∑ i, (a i-b (σ i))^2 := by
  have h := hm.sum_mul_comp_perm_le_sum_mul (σ := σ)
  have h2 := Equiv.sum_comp σ (fun i => b i ^ 2)
  have r : ∀ u v : ℝ, (u-v)^2 = u^2 + v^2 - 2*(u*v) := by intros; ring
  simp only [r,sum_sub_distrib,sum_add_distrib,← mul_sum]
  linarith

theorem transport (M : Matrix ι ι ℝ) (h : M ∈ doublyStochastic ℝ ι)
    (c : ι → ι → ℝ) (a : ℝ) (lb : ∀ σ : Equiv.Perm ι, a ≤ ∑ i, c i (σ i)) :
    a ≤ ∑ i, ∑ j, M i j * c i j := by
  obtain ⟨w, hw, h1, hM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic h
  calc
    a = ∑ σ, w σ*a := by rw [← sum_mul,h1,one_mul]
    _ ≤ ∑ σ, w σ * ∑ i, c i (σ i) :=
        sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (lb σ) (hw σ)
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm,← hM]
      apply sum_congr rfl
      intro i _
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,sum_mul,mul_assoc]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro σ _
      rw [← mul_sum]
      congr 1
      exact (congrFun (Matrix.permMatrix_mulVec σ (v := c i)) i).symm

theorem odds (x y c : ℝ) :
    (min x c - min y c)^2 ≤ (x-y)^2 := by
  rcases le_total x c with h|h <;> rcases le_total y c with g|g
  · rw [min_eq_left h,min_eq_left g]
  · rw [min_eq_left h,min_eq_right g]
    nlinarith
  · rw [min_eq_right h,min_eq_left g]
    nlinarith
  · rw [min_eq_right h,min_eq_right g]
    nlinarith [sq_nonneg (x-y)]

theorem compare (U E : Matrix ι ι ℝ)
    (hr : ∀ i, ∑ j, U i j^2 = 1) (hc : ∀ j, ∑ i, U i j^2 = 1)
    (a b : ι → ℝ) (c : ℝ)
    (hm : Monovary (fun i => min (a i) c) (fun i => min (b i) c))
    (coordinates : ∀ i j, E i j = (a i - b j) * U i j) :
    ∑ i, (min (a i) c-min (b i) c)^2 ≤ ∑ i, ∑ j, E i j^2 := by
  let M : Matrix ι ι ℝ := Matrix.of fun i j => U i j^2
  have h : M ∈ doublyStochastic ℝ ι :=
    mem_doublyStochastic_iff_sum.mpr ⟨fun i j => sq_nonneg _,hr,hc⟩
  refine le_trans (transport M h (fun i j => (min (a i) c-min (b j) c)^2) _
    (sort_min _ _ hm)) ?_
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [coordinates,mul_pow,mul_comm ((a i-b j)^2)]
  exact mul_le_mul_of_nonneg_left (odds _ _ _) (sq_nonneg _)

theorem excess (a b : ι → ℝ) (s δ C : ℝ) (hd : 0 < δ)
    (ht : ∑ i, (a i-b i)^2 ≤ C) :
    (((univ.filter fun i => a i ≤ s).card : ℝ) -
      (univ.filter fun i => b i ≤ s+δ).card)*δ^2 ≤ C := by
  let A := univ.filter fun i => a i ≤ s
  let B := univ.filter fun i => b i ≤ s+δ
  have sub : A ⊆ (A \ B) ∪ B := by
    intro i hi
    by_cases h : i ∈ B
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
  have count := le_trans (card_le_card sub) (card_union_le (A \ B) B)
  have rc : (A.card:ℝ) ≤ ((A \ B).card:ℝ)+B.card := by exact_mod_cast count
  refine le_trans (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr rc) (sq_nonneg δ)) ?_
  calc
    _ = ∑ _i ∈ A \ B, δ^2 := by simp
    _ ≤ ∑ i ∈ A \ B, (a i-b i)^2 := by
      apply sum_le_sum
      intro i hi
      simp [A,B] at hi
      nlinarith [hi.1,hi.2]
    _ ≤ ∑ i, (a i-b i)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)
    _ ≤ _ := ht
end
end Xinghan.OrderedModes
