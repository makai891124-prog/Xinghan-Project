import Closed

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {R I : Type} [Fintype R]


lemma phase_live : ∀ x, phase x ≠ 0 ↔ x ≠ 0 := by decide

lemma seen_iff (A : R → I → Digit) (l : List I) (y : R → Digit) :
    visibility A l y ≠ 0 ↔ ∀ i ∈ l, dot y (column A i) ≠ 0 := by
  induction l with
  | nil => simp [visibility]
  | cons i l ih =>
    change phase (dot y (column A i)) * visibility A l y ≠ 0 ↔ _
    simp [phase_live, ih]

def disagreements (A : R → I → Digit) (l : List I) (y z : R → Digit) : List I :=
    l.filter fun i => decide (dot y (column A i) ≠ dot z (column A i))

lemma phase_flip : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → phase b = -phase a := by decide

lemma relative_sign (A : R → I → Digit) (l : List I) (y z : R → Digit)
    (hy : visibility A l y ≠ 0) (hz : visibility A l z ≠ 0) :
    visibility A l z = if evenSlots (disagreements A l y z) then visibility A l y
                        else -visibility A l y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have f (t : R → Digit) : visibility A (i :: l) t =
      phase (dot t (column A i)) * visibility A l t := rfl
    rw [f] at hy hz
    obtain ⟨hy1,hy2⟩ := mul_ne_zero_iff.mp hy
    obtain ⟨hz1,hz2⟩ := mul_ne_zero_iff.mp hz
    rw [f,f,ih hy2 hz2]
    by_cases h : dot y (column A i) = dot z (column A i)
    · unfold disagreements
      rw [h]
      cases he : evenSlots (l.filter fun j => !decide (dot y (column A j) = dot z (column A j))) <;>
        simp [h,he]
    · have eq := phase_flip _ _ ((phase_live _).mp hy1) ((phase_live _).mp hz1) h
      rw [eq]
      unfold disagreements
      cases he : evenSlots (l.filter fun j => !decide (dot y (column A j) = dot z (column A j))) <;>
        simp [h,he,evenSlots]

theorem coherent_total (A : R → I → Digit) (l : List I) (y : R → Digit)
    (hy : visibility A l y ≠ 0)
    (coh : ∀ z, visibility A l z ≠ 0 → evenSlots (disagreements A l y z) = true) :
    dualTotal A l ≠ 0 := by
  let p := fun z => visibility A l z ≠ 0
  let F := Finset.univ.filter p
  have hF : F.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
  have eq : dualTotal A l = (F.card : ℤ) * visibility A l y := by
    calc
      dualTotal A l = ∑ z ∈ F, visibility A l z := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro z _ hout
        by_contra hn
        exact hout (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
      _ = ∑ _z ∈ F, visibility A l y := by
        refine Finset.sum_congr rfl fun z hz => ?_
        have h := (Finset.mem_filter.mp hz).2
        rw [relative_sign _ _ _ _ hy h,coh z h,ite_eq_left rfl]
      _ = _ := by simp
  rw [eq]
  exact mul_ne_zero (Int.ofNat_ne_zero.mpr (Finset.card_pos.mpr hF).ne') hy

end Xinghan.Plane
