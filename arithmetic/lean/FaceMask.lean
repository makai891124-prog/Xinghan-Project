import FaceDifference

namespace Xinghan.FaceMask
open Finset Xinghan.FaceDifference
set_option maxHeartbeats 1300000

variable {ι α : Type*}

theorem union_cost [DecidableEq α] (s : Finset ι) (f : ι → Finset α) (a : α → ℝ)
    (p : ∀ x, 0 ≤ a x) :
    ∑ x ∈ s.biUnion f, a x ≤ ∑ i ∈ s, ∑ x ∈ f i, a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    calc
      _ ≤ (∑ x ∈ f i, a x) + ∑ x ∈ s.biUnion f, a x := by
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun x _ => p x)
      _ ≤ _ := by gcongr

theorem retained (s : Finset ι) (f : ι → ℝ) (J : Finset α) (a : α → ℝ)
    (hit : α → ι → ℝ) (kept : ι → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (low : 999/1000*u ≤ ∑ i ∈ s, f i^2)
    (bad : ∀ q ∈ J, ∑ i ∈ s, hit q i ≤ a q*u)
    (rows : ∀ i ∈ s, f i^2 ≤ kept i + ∑ q ∈ J, hit q i)
    (budget : ∑ q ∈ J, a q ≤ 99/100) :
    9/1000*u ≤ ∑ i ∈ s, kept i := by
  have b := (sum_le_sum rows)
  rw [sum_add_distrib,sum_comm (s := s) (t := J)] at b
  have h := sum_le_sum bad
  rw [← sum_mul] at h
  linarith [mul_le_mul_of_nonneg_right budget hu]

theorem cumulative (b : ℝ) (a : ℝ) (hb : b ≤ 987/1000) (ha : a ≤ 3/1000) :
    b+a ≤ 99/100 := by linarith

theorem price_gap (M R e : ℝ) (b : M-R ≤ 204624/1000000)
    (r : e+R ≤ 1/2) : M+e ≤ 704624/1000000 := by linarith

theorem top_envelope (t w : ℝ) (b : t ≤ 1/3)
    (s : w ≤ 500352/1000000) :
    1-w-t-1/10000 ≥ 4995/10000-t ∧ 4995/10000-t > 16/100 := by
  constructor <;> linarith

theorem all_directions (S : Mask) (f : Mask → ℝ) (c : ℝ)
    (h0 : f ∅ = 1) (ht : f S = 0) (hc : S.card*c < 1)
    (bad : Mask → ℕ → Prop)
    (proj : ∀ T : Mask, T ⊆ S → T.Nonempty → ∀ i ∈ T,
      ¬ bad T i → |f (T.erase i) + f T| ≤ c) :
    ∃ T : Mask, T ⊆ S ∧ T.Nonempty ∧ ∀ i ∈ T, bad T i := by
  obtain ⟨T,h,n,b⟩ := force S f h0 ht c hc
  refine ⟨T,h,n,fun i hi => ?_⟩
  by_contra p
  exact not_lt_of_ge (proj T h n i hi p) (b i hi)

theorem budget_nonzero (M J a K c E : ℝ) (hk : 0 < K)
    (l : c*M ≤ E) (u : E*a^2 ≤ K*J) :
    c*(M*a^2) ≤ K*J := by nlinarith [mul_le_mul_of_nonneg_right l (sq_nonneg a)]

theorem endpoint (t u : ℝ) (low : 2639*(227354/1200000000:ℝ) ≤ t)
    (h : u+t ≤ 1/2) : u < 8/100000 := by linarith

theorem packed :
    let l : ℝ := 227354/1200000000
    let u : ℝ := 227355/1200000000
    2640*l > 1/2 ∧ 2639*u < 1/2 ∧ 2640*u < 500192/1000000 ∧
    240*u < 455/10000 ∧ 360*u < 683/10000 ∧
    2040*u + 16/100000 + 1/100000 < 3867/10000 := by
  norm_num

end Xinghan.FaceMask
