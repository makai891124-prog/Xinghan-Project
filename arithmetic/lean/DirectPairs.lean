import Mathlib
namespace Xinghan.DirectPairs
open Finset
noncomputable section
set_option maxHeartbeats 1100000
variable {ι : Type} [DecidableEq ι]

def loss (S : Finset ι) (w : ι → ℝ) (bad : ι → ι → Bool) (i : ι) :=
  ∑ j ∈ S.filter (fun j => bad i j), w j

omit [DecidableEq ι] in
theorem keep (S : Finset ι) (w : ι → ℝ) (bad : ι → ι → Bool) (δ : ℝ)
    (h : ∀ i ∈ S, 0 ≤ w i) :
    δ * (∑ i ∈ S.filter (fun i => δ < loss S w bad i), w i) ≤
      ∑ i ∈ S, w i * loss S w bad i := by
  rw [mul_sum]
  refine le_trans (b := ∑ i ∈ S.filter (fun i => δ < loss S w bad i), w i * loss S w bad i)
    (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
  · intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left b.le (h i a)
  · intro i hi _
    refine mul_nonneg (h i hi) (sum_nonneg ?_)
    exact fun j hj => h j (mem_filter.mp hj).1

theorem grow (S : Finset ι) (w : ι → ℝ) (bad : ι → ι → Bool) (δ : ℝ) (hd : 0 ≤ δ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (refl : ∀ i ∈ S, bad i i = true)
    (symm : ∀ i j, bad i j = bad j i) (small : ∀ i ∈ S, loss S w bad i ≤ δ)
    (n : ℕ) (mass : n * δ < ∑ i ∈ S, w i) :
    ∃ T : Finset ι, T ⊆ S ∧ T.card = n ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → bad i j = false := by
  induction n generalizing S with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ n ih =>
    have ne : S.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at mass
      exact (not_lt_of_ge (by positivity)) mass
    obtain ⟨a,ha⟩ := ne
    let R := S.filter fun j => bad a j = false
    have sub : R ⊆ S := filter_subset _ _
    have eq : loss S w bad a + (∑ j ∈ R, w j) = ∑ i ∈ S, w i := by
      simpa [R,loss] using (sum_filter_add_sum_filter_not S (fun j => bad a j = true) w)
    have sr : ∀ i ∈ R, loss R w bad i ≤ δ := by
      intro i hi
      refine le_trans ?_ (small i (sub hi))
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sub)
        (fun j hj _ => hw j (mem_filter.mp hj).1)
    have mr : (n:ℝ) * δ < ∑ i ∈ R, w i := by
      push_cast at mass
      linarith [small a ha]
    obtain ⟨T, ht, hc, hp⟩ := ih R (fun i hi => hw i (sub hi)) (fun i hi => refl i (sub hi)) sr mr
    have avoid : ∀ i ∈ T, bad a i = false := fun i hi => (mem_filter.mp (ht hi)).2
    have na : a ∉ T := fun h => by have := avoid a h; simp [refl a ha] at this
    refine ⟨insert a T,insert_subset ha (ht.trans sub),by rw [card_insert_of_notMem na,hc],?_⟩
    intro i hi j hj hne
    rcases mem_insert.mp hi with ia|hit
    · subst i
      rcases mem_insert.mp hj with ja|hjt
      · exact (hne ja.symm).elim
      · exact avoid _ hjt
    rcases mem_insert.mp hj with ja|hjt
    · subst j
      rw [symm]
      exact avoid _ hit
    exact hp _ hit _ hjt hne

theorem pack (S : Finset ι) (w : ι → ℝ) (bad : ι → ι → Bool) (δ : ℝ) (hd : 0 < δ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (refl : ∀ i ∈ S, bad i i = true)
    (symm : ∀ i j, bad i j = bad j i) (n : ℕ)
    (mass : (n:ℝ)*δ^2 + (∑ i ∈ S, w i * loss S w bad i) < δ * ∑ i ∈ S, w i) :
    ∃ T : Finset ι, T ⊆ S ∧ T.card = n ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → bad i j = false := by
  let R := S.filter fun i => ¬ δ < loss S w bad i
  have sub : R ⊆ S := filter_subset _ _
  have small : ∀ i ∈ R, loss R w bad i ≤ δ := by
    intro i hi
    exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sub)
      (fun j hj _ => hw j (mem_filter.mp hj).1)) (le_of_not_gt (mem_filter.mp hi).2)
  have mr : (n:ℝ)*δ < ∑ i ∈ R, w i := by
    have eq := sum_filter_add_sum_filter_not S (fun j => δ < loss S w bad j) w
    apply lt_of_mul_lt_mul_left _ hd.le
    dsimp [R]
    nlinarith only [mass, keep S w bad δ hw, congrArg (δ * ·) eq]
  obtain ⟨T,hT,hc,hb⟩ := grow R w bad δ hd.le (fun i hi => hw i (sub hi))
      (fun i hi => refl i (sub hi)) symm small n mr
  exact ⟨T,hT.trans sub,hc,hb⟩

theorem popular {α β : Type} [DecidableEq β] (S : Finset α) (f : α → β) (B : Finset β)
    (hf : ∀ i ∈ S, f i ∈ B) (t : ℕ) (size : B.card * t < S.card) :
    ∃ b ∈ B, t < (S.filter (fun i => f i = b)).card := by
  by_contra! h
  have eq := card_eq_sum_card_fiberwise hf
  rw [eq] at size
  exact (not_lt_of_ge (by simpa using sum_le_sum h)) size
end
end Xinghan.DirectPairs
