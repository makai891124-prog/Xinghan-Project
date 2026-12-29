import Sight

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {R I : Type} [Fintype R] [Fintype I]


/-- The same residue can be read from the row or the column side. -/
lemma dot_reciprocity (A : R → I → Digit) (s : I → Digit) (y : R → Digit) :
    dot y (resultVec A s) = ∑ j, dot y (column A j) * s j := by
  unfold dot resultVec column
  simp only [dot,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

/-- No row probe seeing every selected switch can see any additional one. -/
def ClosedSupport (A : R → I → Digit) (l : List I) : Prop :=
  ∀ y, visibility A l y ≠ 0 → ∀ i, i ∉ l → dot y (column A i) = 0

theorem closed_echo (A : R → I → Digit) (l : List I)
    (ev : evenSlots l = true) (cl : ClosedSupport A l) (s : I → Digit)
    (hs : ∀ i, i ∈ l → s i = 0) :
    echo A l (0 - resultVec A s) = dualTotal A l * 2 := by
  unfold echo dualTotal
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : visibility A l y = 0
  · rw [hy,zero_mul,zero_mul]
  have he : dot y (resultVec A s) = 0 := by
    rw [dot_reciprocity]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ l
    · rw [hs _ hi,mul_zero]
    · rw [cl _ hy i hi,zero_mul]
  have h0 : dot y (0 : R → Digit) = 0 := by simp [dot]
  rw [dot_sub_right,he,h0,sub_zero,signal,ev,ite_eq_left rfl]
  rfl

/-- For a maximal support, integer nonvanishing suffices for the homogeneous
    problem even when the signed sum is divisible by three. -/
theorem closed_balance (A : R → I → Digit) {l : List I} (nd : l.Nodup)
    (ev : evenSlots l = true) (cl : ClosedSupport A l)
    (nz : dualTotal A l ≠ 0) {s : I → Digit} (hs : Live s) :
    ∃ t, Live t ∧ resultVec A t = 0 ∧ ∀ i, i ∉ l → t i = s i := by
  let u := fun i => if i ∈ l then 0 else s i
  have hu (i : I) : u i = 0 ↔ i ∈ l := by
    by_cases h : i ∈ l <;> simp [u,h,hs i]
  have he : echo A l (0 - resultVec A u) ≠ 0 := by
    rw [closed_echo _ _ ev cl u (fun i => (hu i).mpr)]
    exact mul_ne_zero nz (by decide)
  obtain ⟨t,ht,hc,hf⟩ := frozen_recover A l nd u hu 0 he
  exact ⟨t,ht,hc,fun i hi => (hf i hi).trans (ite_eq_right hi)⟩

end Xinghan.Plane
