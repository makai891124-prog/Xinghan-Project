import CountByMarks

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}
variable {B F : I → Bool}

lemma prefix_empty (z : DiskOrder Q) (c : whole Q (· < i)) (B : I → Bool) :
    beforeHeight B (passed z B) i = 0 := by
  rw [height_parts]
  apply Finset.sum_eq_zero
  intro k _
  have r := turn_same (prior_turn z k)
  have t : priorVisit z k < i ↔ k < i := ⟨c r,c (z.eqv.symm r)⟩
  simp [stepPart,t]

lemma prefix_white (z : DiskOrder Q) (c : whole Q (· < i))
    (m : markWeight B F ≠ 0) (h : Resonates (incidenceGrid B F) Q) :
    bandSign (incidenceGrid B F) i = 1 := by
  have t : exactFlags B F := Classical.byContradiction fun p => m (ite_eq_right p)
  have v : signatureWeight B F ≠ 0 := by rwa [markWeight,ite_eq_left t] at m
  have r := strict_height v i
  rw [transported_grid t z h,prefix_empty z c] at r
  have q : ¬shuts (incidenceGrid B F) i := by
    intro d
    rw [(t.1 i).mp d] at r
    exact (by decide : ¬ ((1 : ℤ) ≤ 0)) r
  rw [bandSign,leftPulse,h.even _ c,glow,ite_eq_right q,one_mul]

lemma grid_connection (z : DiskOrder Q) (m : markWeight B F ≠ 0)
    (h : Resonates (incidenceGrid B F) Q)
    (step : ∀ ⦃i j⦄, nextTo i j →
      bandSign (incidenceGrid B F) i = bandSign (incidenceGrid B F) j → Q i j)
    (first : ∀ k, i ≤ k) (last : ∀ k, k ≤ j) : Q i j := by
  obtain ⟨l,u,e⟩ := end_of_first z i
  rcases (last l).eq_or_lt with d|d
  · exact d ▸ u
  obtain ⟨k,t⟩ := next_exists d
  have void : whole Q (· < i) := fun _ _ _ r => False.elim (not_lt_of_ge (first _) r)
  have no : ¬shuts Q i := fun ⟨k,t,_⟩ => not_lt_of_ge (first k) t
  have w := outer_whole z (z.eqv.symm u) e no
  have sep : whole Q (· < k) := by
    intro s v f r
    have y : s ≤ l := le_of_not_gt fun b => not_lt_of_ge (t.2 s b) r
    exact lt_of_le_of_lt (w f ⟨y,not_lt_of_ge (first s)⟩).1 t.1
  have same := (h.bands u).symm.trans
    ((prefix_white z void m h).trans (prefix_white z sep m h).symm)
  exact False.elim (e ⟨k,t.1,step t same⟩)

end Xinghan.Plane
