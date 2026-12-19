import Mathlib

set_option autoImplicit false
namespace Xinghan.BranchScore

open Finset

variable {ι : Type*}

/-- Scaling the opposition to a positive constant only by charges forced with it. -/
theorem conditional_clip (s : Finset ι) (a u h : ι → ℝ) (v e : ℝ)
    (hh : ∀ i ∈ s, 0 ≤ h i ∧ h i ≤ v)
    (hv : 0 ≤ v) (he : 0 ≤ e)
    (response : 1+v-e ≤ ∑ i ∈ s, a i)
    (hit : (1 ≤ ∑ i ∈ s, u i) ∨
      (∀ i ∈ s, a i ≤ (1+h i)*u i ∧ 0 ≤ u i)) :
    1-e ≤ ∑ i ∈ s, u i := by
  rcases hit with h|h
  · linarith only [he,h]
  · have bound : ∑ i ∈ s, a i ≤ ∑ i ∈ s, (1+v)*u i := by
      refine sum_le_sum fun i hi => le_trans (h i hi).1 ?_
      exact mul_le_mul_of_nonneg_right (by linarith [(hh i hi).2]) (h i hi).2
    rw [← mul_sum] at bound
    apply le_of_mul_le_mul_left _ (show 0 < 1+v by linarith)
    linarith only [response,bound,mul_nonneg hv he]

theorem capped_incomparable (s : Finset ι) (rank : ι → ℕ)
    (rel : ι → ι → Prop) [∀ i j, Decidable (rel i j)]
    (u : ι → ℝ) (ε : ℝ) (he : 0 < ε)
    (hproper : ∀ i ∈ s, ∀ j ∈ s, rel i j → i ≠ j → rank i < rank j)
    (self : ∀ i ∈ s, rel i i)
    (cap : ∀ i ∈ s, ε < u i → ∑ j ∈ s.filter (fun j => rel j i), u j ≤ 1)
    (big : 1+s.card*ε < ∑ i ∈ s, u i) :
    ∃ i ∈ s, ∃ j ∈ s, ε < u i ∧ ε < u j ∧ ¬rel i j ∧ ¬rel j i := by
  classical
  let t := s.filter fun i => ε < u i
  have nt : t.Nonempty := by
    by_contra! hn
    have hlow : ∑ i ∈ s, u i ≤ ∑ _ ∈ s, ε := by
      refine sum_le_sum fun i hi => le_of_not_gt ?_
      intro h
      have : i ∈ t := mem_filter.mpr ⟨hi,h⟩
      simp [hn] at this
    rw [sum_const,nsmul_eq_mul] at hlow
    linarith
  obtain ⟨i,hi,hi'⟩ := exists_max_image t rank nt
  obtain ⟨his,hu⟩ := mem_filter.mp hi
  let r := s.filter fun j => ¬rel j i
  have high : s.card*ε < ∑ j ∈ r, u j := by
    have z := sum_filter_add_sum_filter_not s (fun j => rel j i) u
    unfold r
    linarith only [z,cap i his hu,big]
  have exists_j : ∃ j ∈ r, ε < u j := by
    by_contra! h
    have lo : ∑ j ∈ r, u j ≤ ∑ _ ∈ r, ε := sum_le_sum h
    rw [sum_const,nsmul_eq_mul] at lo
    have hc : (r.card : ℝ) ≤ s.card := by exact_mod_cast card_filter_le _ _
    linarith only [lo,high,mul_le_mul_of_nonneg_right hc he.le]
  obtain ⟨j,hjr,hj⟩ := exists_j
  obtain ⟨hjs,hn⟩ := mem_filter.mp hjr
  refine ⟨i,his,j,hjs,hu,hj,?_,hn⟩
  intro hij
  have ne : i ≠ j := by rintro rfl; exact hn (self i his)
  exact (not_lt_of_ge (hi' j (mem_filter.mpr ⟨hjs,hj⟩))) (hproper i his j hjs hij ne)

theorem missed_positive (s : Finset ι) (a u h : ι → ℝ) (v gap e : ℝ)
    (hg : 0 ≤ gap) (hg' : gap ≤ 1/6) (he : e ≤ gap)
    (hv : 0 ≤ v)
    (hu : ∀ i ∈ s, 0 ≤ u i)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ (1+h i)*u i ≤ a i)
    (lo : 1+3*gap < ∑ i ∈ s, u i)
    (hi : ∑ i ∈ s, a i ≤ 1+v+e) :
    ∃ i ∈ s, 0 < u i ∧ gap < v-h i := by
  by_contra! h
  have hb : ∑ i ∈ s, (1+v)*u i ≤ ∑ i ∈ s, (a i + gap*u i) := by
    refine sum_le_sum fun i hi => ?_
    rcases le_or_gt (u i) 0 with hn|hp
    · have hz := le_antisymm hn (hu i hi)
      simp [hz,(ha i hi).1]
    · linarith only [(ha i hi).2,mul_le_mul_of_nonneg_right (h i hi hp) hp.le]
  rw [← mul_sum,sum_add_distrib,← mul_sum] at hb
  have hh : 0 < 1+v-gap := by linarith
  linarith only [hb,hi,he,hg,mul_lt_mul_of_pos_left lo hh,mul_nonneg hg hv,
    mul_le_mul_of_nonneg_left hg' hg]

theorem pair_identity (s : Finset ι) (q r : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, (q j-q i)*(r i-r j)) =
      2*((∑ i ∈ s, q i)*(∑ i ∈ s, r i)-s.card*(∑ i ∈ s, q i*r i)) := by
  simp only [sub_mul,mul_sub,sum_sub_distrib,sum_const,nsmul_eq_mul,
    ← mul_sum,← sum_mul]
  ring

theorem share_changes (a x y c : ℝ) (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y)
    (cap : a ≤ 2*x) (diff : c < a/x-a/y) (hc : 0 ≤ c) :
    c*y < 2*(y-x) := by
  have key : c*x*y < a*(y-x) := by
    field_simp at diff
    linarith only [diff]
  have h : 0 < y-x := pos_of_mul_pos_right
    (lt_of_le_of_lt (mul_nonneg (mul_nonneg hc hx.le) hy.le) key) ha
  apply lt_of_mul_lt_mul_left _ hx.le
  linarith only [key,mul_le_mul_of_nonneg_right cap h.le]

theorem two_tails (u v b e m : ℝ)
    (h : 4*e ≤ m)
    (norm : m ≤ u+v+b) (band : b ≤ m/4)
    (balance : |u-v| ≤ e) :
    m/4 ≤ u ∧ m/4 ≤ v := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp balance
  constructor <;> linarith

theorem stable_gap (j m q v : ℝ) (hm : 0.870 ≤ m)
    (hj : 7.395 * m ≤ j + 0.0001) (hq : q ≤ 6.424)
    (hv : v ≤ q) : 0.009 < j-v := by
  linarith

theorem branch_ratio (a x y c : ℝ) (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y)
    (cap : a ≤ x) (diff : c < a/x-a/y) (hc : 0 ≤ c) :
    c*y < y-x := by
  have key : c*x*y < a*(y-x) := by
    field_simp at diff
    linarith only [diff]
  have h : 0 < y-x := pos_of_mul_pos_right
    (lt_of_le_of_lt (mul_nonneg (mul_nonneg hc hx.le) hy.le) key) ha
  apply lt_of_mul_lt_mul_left _ hx.le
  linarith only [key,mul_le_mul_of_nonneg_right cap h.le]

end Xinghan.BranchScore

#print axioms Xinghan.BranchScore.conditional_clip
#print axioms Xinghan.BranchScore.capped_incomparable
#print axioms Xinghan.BranchScore.missed_positive
#print axioms Xinghan.BranchScore.pair_identity
#print axioms Xinghan.BranchScore.share_changes
#print axioms Xinghan.BranchScore.two_tails
#print axioms Xinghan.BranchScore.stable_gap
#print axioms Xinghan.BranchScore.branch_ratio
