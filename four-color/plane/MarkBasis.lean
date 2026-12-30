import MarkGrid

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}
variable {B F : I → Bool}

lemma grid_survives (z : DiskOrder P) (h : exactFlags B (passed z B)) :
    Resonates (incidenceGrid B (passed z B)) P := by
  apply flags_suffice z
  intro i j t
  have d := turn_one z (turn_visits z i) t
  exact (h.2.1 i).trans (by rw [h.1 j,passed,d])

def markWeight (B F : I → Bool) : ℤ := if exactFlags B F then signatureWeight B F else 0

lemma one_outgoing (z : DiskOrder P) (B : I → Bool) :
    (∑ F : I → Bool,
      markWeight B F * (if Resonates (incidenceGrid B F) P then 1 else 0)) =
      signatureWeight B (passed z B) := by
  rw [Finset.sum_eq_single_of_mem (passed z B) (Finset.mem_univ _)]
  · by_cases h : exactFlags B (passed z B)
    · rw [markWeight,ite_eq_left h,ite_eq_left (grid_survives z h),mul_one]
    · have d : signatureWeight B (passed z B) = 0 :=
        Classical.byContradiction (fun e => h (marks_exist z e))
      rw [markWeight,ite_eq_right h,zero_mul,d]
  · intro F _ d
    by_cases h : exactFlags B F
    · rw [ite_eq_right (fun e => d (transported_grid h z e)),mul_zero]
    · rw [markWeight,ite_eq_right h,zero_mul]

theorem mark_basis (z : DiskOrder P) :
    (∑ B : I → Bool, ∑ F : I → Bool, markWeight B F *
      (if Resonates (incidenceGrid B F) P then 1 else 0)) =
    ∑ b : I → Bool, if firstFixed P b then (1 : ℤ) else 0 := by
  simp only [one_outgoing z,turn_sum z]

end Xinghan.Plane
