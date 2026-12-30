import RecoverDisk

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}

/-- This linear functional pairs starts with ends. It does not use the partners. -/
def markSum (P : I → I → Prop) (w : I → ℤ) (c : ℤ) :=
  (∑ j, if shuts P j then w j else 0) - ∑ i, if opens P i then w i + c else 0

def arcBill (P : I → I → Prop) (z : DiskOrder Q) (w : I → ℤ) (c : ℤ) (i : I) :=
  if opens P i then w (visits z i) - (w i + c) else 0

lemma mark_transport (z : DiskOrder Q) (h : Resonates P Q) (w : I → ℤ) (c : ℤ) :
    markSum P w c = ∑ i, arcBill P z w c i := by
  rw [markSum,← Equiv.sum_comp (visits z) (fun j => if shuts P j then w j else 0),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← propext (transfer_flags z h (turn_visits z i)),arcBill]
  split <;> simp

lemma forward_visit (z : DiskOrder P) (i : I) : opens P i ↔ i < visits z i := by
  rcases turn_visits z i with t|⟨a,b,_⟩
  · exact iff_of_true (hop_start t) t.lt
  · exact iff_of_false b (not_lt_of_ge (wrap_le z a b))

lemma arcBill_le (P : I → I → Prop) (z : DiskOrder Q) (w : I → ℤ) (c : ℤ)
    (step : ∀ ⦃i j⦄, i < j → w i + c ≤ w j)
    (back : ∀ ⦃i j⦄, j ≤ i → w j ≤ w i + c) (i : I) :
    arcBill P z w c i ≤ arcBill Q z w c i := by
  unfold arcBill
  by_cases h : opens Q i
  · have e := step ((forward_visit z i).mp h)
    rw [ite_eq_left h]
    split <;> omega
  · have e := back (le_of_not_gt (mt (forward_visit z i).mpr h))
    rw [ite_eq_right h]
    split <;> omega

lemma mark_domination (z : DiskOrder Q) (h : Resonates P Q) (w : I → ℤ) (c : ℤ)
    (step : ∀ ⦃i j⦄, i < j → w i + c ≤ w j)
    (back : ∀ ⦃i j⦄, j ≤ i → w j ≤ w i + c) :
    markSum P w c ≤ markSum Q w c := by
  rw [mark_transport z h,mark_transport z (self_resonates z)]
  exact Finset.sum_le_sum fun i _ => arcBill_le _ _ _ _ step back i

def twiceRank (i : I) : ℤ :=
  2 * ((Fintype.orderIsoFinOfCardEq I rfl).symm i).val

lemma rank_jump (e : i < j) : twiceRank i + 1 < twiceRank j := by
  have h := Fin.val_strictMono ((Fintype.orderIsoFinOfCardEq I rfl).symm.strictMono e)
  unfold twiceRank
  omega

lemma rank_back (e : j ≤ i) : twiceRank j < twiceRank i + 1 := by
  rcases e.eq_or_lt with rfl|e
  · omega
  have t := rank_jump e
  omega

def arcScore (P : I → I → Prop) := markSum P twiceRank 1

/-- Each forward arc pays twice its length minus one. Every backward or
    stationary turn would make a strictly negative contribution. -/
theorem score_rigid (a : DiskOrder P) (z : DiskOrder Q) (h : Resonates P Q)
    (d : arcScore Q ≤ arcScore P) : P = Q := by
  have e : ∀ i, opens P i ↔ opens Q i := by
    have step : ∀ ⦃i j : I⦄, i < j → twiceRank i + 1 ≤ twiceRank j := fun _ _ t => (rank_jump t).le
    have back : ∀ ⦃i j : I⦄, j ≤ i → twiceRank j ≤ twiceRank i + 1 := fun _ _ t => (rank_back t).le
    have m := le_antisymm (mark_domination z h _ _ step back) d
    rw [mark_transport z h,mark_transport z (self_resonates z)] at m
    intro i
    have q := (Finset.sum_eq_sum_iff_of_le (fun i _ =>
      arcBill_le P z _ _ step back i)).mp m i (Finset.mem_univ _)
    unfold arcBill at q
    constructor
    · intro t
      by_contra f
      have l := rank_back (le_of_not_gt (mt (forward_visit z i).mpr f))
      rw [ite_eq_left t,ite_eq_right f] at q
      omega
    · intro t
      by_contra f
      have l := rank_jump ((forward_visit z i).mp t)
      rw [ite_eq_right f,ite_eq_left t] at q
      omega
  apply recover_disk a z e
  intro j
  obtain ⟨i,rfl⟩ := (visits z).surjective j
  exact (transfer_flags z h (turn_visits z i)).symm.trans
    ((e i).trans (turn_pair (turn_visits z i)))

end Xinghan.Plane
