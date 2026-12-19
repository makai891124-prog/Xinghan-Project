import MixedGram
namespace Xinghan.BoundaryGram
open Finset
variable {ι ν : Type*} {D B : Finset ι} {R P A : Finset ν}
    {g v : ι → ℝ} {Q X rho : ℝ}

def form (D : Finset ι) (M : ι → ι → ℝ) (v : ι → ℝ) :=
  ∑ i ∈ D, ∑ j ∈ D, M i j * v i * v j

/-- The uncontrolled matrix is confined to one submatrix, so only a
local coefficient estimate is needed there. -/
theorem restrict (h : B ⊆ D) (M : ι → ι → ℝ) (v : ι → ℝ)
    (hs : ∀ i j, M i j ≠ 0 → i ∈ B ∧ j ∈ B) :
    form D M v = form B M v := by
  unfold form
  symm
  refine (sum_subset h (f:=fun i => ∑ j ∈ B, M i j * v i * v j) ?_).trans ?_
  · intro i _ hn
    exact sum_eq_zero fun j _ => by
      have h0 : M i j = 0 := by by_contra hx;exact hn (hs i j hx).1
      rw [h0,zero_mul,zero_mul]
  · refine sum_congr rfl fun i _ => sum_subset h ?_
    intro j _ hn
    have h0 : M i j = 0 := by by_contra hx;exact hn (hs i j hx).2
    rw [h0,zero_mul,zero_mul]

structure Error (D : Finset ι) (g v : ι → ℝ) (Q : ℝ) (M : ι → ι → ℝ) (δ K : ℝ) : Prop where
  symm : ∀ i j, M i j = M j i
  row : ∀ i ∈ D, ∑ j ∈ D, |M i j| ≤ δ * g i
  pos : 0 ≤ δ
  norm : ∑ i ∈ D, g i * (v i)^2 ≤ K * Q
  small : δ*K ≤ 1/8

theorem control {M : ι → ι → ℝ} {δ K : ℝ} (h : Error D g v Q M δ K)
    (hq : 0 ≤ Q) : -(Q/8) ≤ form D M v := by
  have a := Mixed.gram_error v h.symm h.row h.pos h.norm
  unfold form
  linarith only [(abs_le.mp a).1,mul_le_mul_of_nonneg_right h.small hq]

theorem common_lower [DecidableEq ν] {M T : ι → ι → ℝ} {δ δ' K K' : ℝ}
    (hB : B ⊆ D) (hs : ∀ i j, T i j ≠ 0 → i ∈ B ∧ j ∈ B)
    (hm : Error D g v Q M δ K) (ht : Error B g v Q T δ' K')
    (hq : 0 ≤ Q) (hx : 0 < X) (hl : 3/4 ≤ rho)
    (F W : ν → ℝ) (hp : P ⊆ R) (hw : ∀ p ∈ R, W p ≤ if p ∈ P then 1 else 0)
    (hex : ∑ p ∈ R, W p * F p ^2 = X*(rho*Q + form D M v + form D T v)) :
    X*Q/2 ≤ ∑ p ∈ P, F p ^2 := by
  have he : ∑ p ∈ R, W p * F p ^2 ≤ ∑ p ∈ P, F p ^2 := by
    calc
      _ ≤ ∑ p ∈ R, if p ∈ P then F p ^2 else 0 := by
        refine sum_le_sum fun p hp' => ?_
        simpa only [ite_mul,one_mul,zero_mul] using
          mul_le_mul_of_nonneg_right (hw p hp') (sq_nonneg (F p))
      _ = _ := by rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hp]
  rw [hex,restrict hB T v hs] at he
  refine le_trans ?_ he
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hx.le
  linarith only [control hm hq,control ht hq,mul_le_mul_of_nonneg_right hl hq]

/-- The empty rows are removed with an independent test. The signed
sieve is no longer used, and the test need only have a bounded norm. -/
theorem active_lower [DecidableEq ν] (F U : ν → ℝ) (hp : A ⊆ P)
    (he : ∀ p ∈ P, p ∉ A → F p = U p)
    {C : ℝ} (hc : 0 < C)
    (hlo : X*Q/2 ≤ ∑ p ∈ P, (F p)^2)
    (ht : ∑ p ∈ P, U p * F p ≤ X*Q/8)
    (hu : ∑ p ∈ P, (U p)^2 ≤ C*X*Q) :
    X*Q ≤ 4*(1+2*C)*∑ p ∈ A, (F p)^2 := by
  have hA : (∑ p ∈ A, (F p)^2) = ∑ p ∈ P, if p ∈ A then (F p)^2 else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hp]
  have h : 8*C*((∑ p ∈ P, (F p)^2) - ∑ p ∈ P, U p * F p) ≤
      8*C*(1+2*C)*(∑ p ∈ A, (F p)^2) + ∑ p ∈ P, (U p)^2 := by
    rw [hA,← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p hh => ?_
    by_cases ha : p ∈ A
    · rw [ite_eq_left ha];linarith only [sq_nonneg (U p+4*C*F p)]
    · rw [ite_eq_right ha,he p hh ha];nlinarith [sq_nonneg (U p)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*C by positivity)
  linarith only [h,hu,mul_le_mul_of_nonneg_left hlo hc.le,mul_le_mul_of_nonneg_left ht hc.le]
end Xinghan.BoundaryGram
