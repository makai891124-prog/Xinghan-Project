import Mathlib
namespace Xinghan.LabelMetric
open Finset
variable {α : Type*} [DecidableEq α]

def agreeCost (A S T : Finset α) (c : ℚ) : ℚ :=
  if A ⊆ S ↔ A ⊆ T then 0 else c

def dist (K : Finset (Finset α)) (w : Finset α → ℚ) (S T : Finset α) :=
  ∑ A ∈ K, agreeCost A S T (w A)

def mass (K : Finset (Finset α)) (w : Finset α → ℚ) (S : Finset α) :=
  ∑ A ∈ K, if A ⊆ S then w A else 0

variable {S T U : Finset α} {K : Finset (Finset α)} {w : Finset α → ℚ}

theorem value (K : Finset (Finset α)) (w : Finset α → ℚ) (S T : Finset α) :
    dist K w S T = mass K w S + mass K w T - 2*mass K w (S ∩ T) := by
  unfold dist mass
  rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun A _ => ?_
  by_cases h : A ⊆ S <;> by_cases k : A ⊆ T <;>
    simp [agreeCost,subset_inter_iff,h,k]
  ring

theorem via {c : ℚ} (hc : 0 ≤ c) (A S U T : Finset α) :
    agreeCost A S T c ≤ agreeCost A S U c + agreeCost A U T c := by
  by_cases h : A ⊆ S <;> by_cases k : A ⊆ U <;> by_cases l : A ⊆ T <;>
    simp [agreeCost,h,k,l] <;> linarith

theorem triangle (hw : ∀ A ∈ K, 0 ≤ w A) (S U T : Finset α) :
    dist K w S T ≤ dist K w S U + dist K w U T := by
  unfold dist
  rw [← sum_add_distrib]
  exact sum_le_sum fun A ha => via (hw A ha) _ _ _ _

theorem geodesic (hw : ∀ A ∈ K, 0 < w A)
    (hs : ∀ a ∈ S ∩ T, {a} ∈ K) (hu : U.Nonempty → U ∈ K) :
    dist K w S U + dist K w U T = dist K w S T ↔
    S ∩ T ⊆ U ∧ (U ⊆ S ∨ U ⊆ T) := by
  unfold dist
  rw [← sum_add_distrib,← sub_eq_zero,← sum_sub_distrib,
    sum_eq_zero_iff_of_nonneg (fun A h => sub_nonneg.mpr (via (hw A h).le A S U T))]
  constructor
  · intro h
    constructor
    · intro a ha
      obtain ⟨ha₁,ha₂⟩ := mem_inter.mp ha
      by_contra hn
      have h0 := h {a} (hs a ha)
      simp [agreeCost,ha₁,ha₂,hn] at h0
      linarith [hw {a} (hs a ha)]
    · by_contra! hn
      have ne : U.Nonempty := nonempty_iff_ne_empty.mpr (fun e => hn.1 (by simp [e]))
      have h0 := h U (hu ne)
      simp [agreeCost,hn.1,hn.2] at h0
      linarith [hw U (hu ne)]
  · rintro ⟨hc,hu'⟩ A _
    have he (h : A ⊆ S) (k : A ⊆ T) := (subset_inter_iff.mpr ⟨h,k⟩).trans hc
    have hl (h : A ⊆ U) : A ⊆ S ∨ A ⊆ T :=
      hu'.imp (fun he => h.trans he) (fun he => h.trans he)
    by_cases h : A ⊆ S <;> by_cases k : A ⊆ U <;> by_cases l : A ⊆ T <;>
      simp [agreeCost,h,k,l] <;> tauto

end Xinghan.LabelMetric
