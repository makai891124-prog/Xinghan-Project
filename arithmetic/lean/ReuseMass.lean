import Frontier

namespace Xinghan.Spectrum
open Finset

/-- A fractional packing of finite sets of rows. Each packet supplies a
local energy floor. The load condition counts actual occurrences of p. -/
theorem share {ι : Type*} (I : Finset ι) (R : Finset ℕ) (F : ι → Finset ℕ)
    (m : ι → ℚ) (C H : ℚ) (r : ℕ → ℚ)
    (hR : ∀ i ∈ I, F i ⊆ R) (hm : ∀ i ∈ I, 0 ≤ m i)
    (hl : ∀ p ∈ R, ∑ i ∈ I.filter (fun i => p ∈ F i), m i ≤ H)
    (h : ∀ i ∈ I, C ≤ ∑ p ∈ F i, (r p)^2) :
    C * (∑ i ∈ I, m i) ≤ H * (∑ p ∈ R, (r p)^2) := by
  calc
    _ ≤ ∑ i ∈ I, m i * ∑ p ∈ F i, (r p)^2 := by
      rw [mul_sum]
      exact sum_le_sum fun i hi => by
        rw [mul_comm C]
        exact mul_le_mul_of_nonneg_left (h i hi) (hm i hi)
    _ = ∑ i ∈ I, ∑ p ∈ R, if p ∈ F i then m i * (r p)^2 else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [mul_sum,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hR i hi)]
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun p hp => ?_
      rw [← sum_filter,← sum_mul]
      exact mul_le_mul_of_nonneg_right (hl p hp) (sq_nonneg _)

def stock (N j : ℕ) (B : ℚ) : Prop :=
  ∃ (I : Finset ℕ) (F : ℕ → Finset ℕ) (m : ℕ → ℚ) (C H : ℚ),
    0 < H ∧ H*B ≤ C*(∑ i ∈ I, m i) ∧
    (∀ i ∈ I, F i ⊆ activeRows N j) ∧ (∀ i ∈ I, 0 ≤ m i) ∧
    (∀ p ∈ activeRows N j, ∑ i ∈ I.filter (fun i => p ∈ F i), m i ≤ H) ∧
    ∀ i ∈ I, ∀ w, allowed N w → C ≤ energy N (F i) w

theorem stock_bound {N j : ℕ} {B : ℚ} (hs : stock N j B)
    (w : ℕ →₀ ℚ) (hw : allowed N w) :
    B ≤ energy N (activeRows N j) w := by
  obtain ⟨I,F,m,C,H,hH,h,hR,hm,hl,he⟩ := hs
  exact le_of_mul_le_mul_left (h.trans
    (share I _ F m C H (residual N w) hR hm hl (fun i hi => he i hi w hw))) hH

theorem uniform (j K : ℕ) (hj : 3 ≤ j)
    (h : ∀ m : ℕ, 2 < m → K ≤ 2*m → j^3 < 2*m → 4 ∣ 2*m →
      Real.exp 10 < ((2*m:ℕ):ℝ) → LocalGRH (2*m) → shortFalls m j →
      stock (2*m) j 2) : ¬ Prepared := by
  rw [jointReduction]
  intro g
  obtain ⟨m,hm,hk,hn,h4,hs,hg,hf,hr⟩ := g j hj K
  apply (Parity.obstruction_iff (2*m) j (by omega)).mp _ hr
  exact (Parity.complete _ _ (by omega)).mpr (stock_bound (h m hm hk hn h4 hs hg hf))

/-- Lower bound for binary classification using only an observable label.
The same argument works for any deterministic postprocessing. -/
theorem parity_ambiguity {α : Type*} (I : Finset α) (a b : α → ℕ) (f : α → Bool) :
    ∑ q ∈ I, min (a q) (b q) ≤ ∑ q ∈ I, if f q then a q else b q := by
  apply sum_le_sum
  intro q _
  split
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem parity_exact {α : Type*} (I : Finset α) (a b : α → ℕ) :
    ∃ f : α → Bool, ∑ q ∈ I, min (a q) (b q) = ∑ q ∈ I, if f q then a q else b q := by
  refine ⟨fun q => decide (a q ≤ b q),sum_congr rfl (fun q _ => ?_)⟩
  by_cases h : a q ≤ b q
  · simp [h]
  · simp [h,min_eq_right (le_of_not_ge h)]

/-- No collection of queries factoring through the label, even followed by
an arbitrary decision rule, can recover opposite signs in a common fibre. -/
theorem label_errors {Y : Type*} (N : ℕ) (R : Finset ℕ)
    (evenCount : ℕ → Bool) (observe : Finset ℕ → Y) (f : Y → Bool) :
    ∑ A ∈ R.image (Uniform.label N),
      min ((R.filter fun p => Uniform.label N p = A ∧ evenCount p = true).card)
          ((R.filter fun p => Uniform.label N p = A ∧ evenCount p = false).card) ≤
      (R.filter fun p => evenCount p ≠ f (observe (Uniform.label N p))).card := by
  let D := R.filter fun p => evenCount p ≠ f (observe (Uniform.label N p))
  have e : D.card = ∑ A ∈ R.image (Uniform.label N),
      (D.filter fun p => Uniform.label N p = A).card := by
    have u := card_eq_sum_card_fiberwise (s:=D) (t:=R.image (Uniform.label N))
      (f:=Uniform.label N) (fun p hp => mem_image_of_mem _ (mem_filter.mp hp).1)
    exact u
  apply le_trans _ e.ge
  apply sum_le_sum
  intro A _
  cases h : f (observe A) with
  | false =>
    apply (min_le_left _ _).trans
    refine card_le_card fun p hp => ?_
    obtain ⟨hr,hl,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hr,by simp [he,hl,h]⟩,hl⟩
  | true =>
    apply (min_le_right _ _).trans
    refine card_le_card fun p hp => ?_
    obtain ⟨hr,hl,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hr,by simp [he,hl,h]⟩,hl⟩

end Xinghan.Spectrum
