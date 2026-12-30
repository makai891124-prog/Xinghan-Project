import ArcScore

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}

def afterCut (u i : I) : ℤ := if i ≤ u then 0 else 1

omit [Fintype I] in
lemma cut_mono (u : I) : Monotone (afterCut u) := by
  intro i j e
  unfold afterCut
  by_cases t : j ≤ u
  · simp [t,e.trans t]
  · rw [ite_eq_right t]
    split <;> decide

lemma cut_zero (z : DiskOrder P) (u : I) (h : whole P (fun k => k ≤ u)) :
    markSum P (afterCut u) 0 = 0 := by
  rw [mark_transport z (self_resonates z)]
  apply Finset.sum_eq_zero
  intro i _
  have s := turn_same (turn_visits z i)
  have q : i ≤ u ↔ visits z i ≤ u := ⟨h s,h (z.eqv.symm s)⟩
  simp [arcBill,afterCut,q]

lemma cut_inherited (a : DiskOrder P) (z : DiskOrder Q) (h : Resonates P Q)
    (u : I) (sep : whole Q (fun k => k ≤ u)) : whole P (fun k => k ≤ u) := by
  let w := afterCut u
  have le : markSum P w 0 ≤ 0 := by
    apply le_trans _ (cut_zero z u sep).le
    exact mark_domination z h _ _
      (fun i j t => (add_zero _).le.trans (cut_mono u t.le))
      (fun i j t => (cut_mono u t).trans (add_zero _).ge)
  rw [mark_transport a (self_resonates a)] at le
  have nn (i : I) (_ : i ∈ Finset.univ) : (0 : ℤ) ≤ arcBill P a w 0 i := by
    unfold arcBill
    split
    next q =>
      rw [add_zero]
      exact sub_nonneg.mpr (cut_mono u ((forward_visit a i).mp q).le)
    next => exact le_rfl
  have eq := le_antisymm (Finset.sum_le_sum nn) (le.trans (by simp))
  have pick := (Finset.sum_eq_sum_iff_of_le nn).mp eq
  intro i j s r
  have same : w i = w j := by
    apply along_hops (Q:=fun k l => w k = w l) a ⟨fun _ => rfl,Eq.symm,Eq.trans⟩ _ s
    intro k l e
    have t := pick k (Finset.mem_univ _)
    rw [arcBill,ite_eq_left (hop_start e),turn_one a (turn_visits a k) (.inl e),add_zero] at t
    exact (sub_eq_zero.mp t.symm).symm
  by_contra m
  change ¬ j ≤ u at m
  simp [w,afterCut,r,m] at same

/-- On a gap with no crossing arc, both positions have the same band. -/
lemma consecutive_band (P : I → I → Prop) (e : i < j) (adj : ∀ k, i < k → j ≤ k)
    (sep : whole P (fun k => k ≤ i)) :
    bandSign P i = bandSign P j := by
  have p : ¬opens P i := fun ⟨k,t,q⟩ => not_lt_of_ge (sep q le_rfl) t
  have s : ¬shuts P j := by
    rintro ⟨k,t,q⟩
    have u : k ≤ i := le_of_not_gt fun m => not_lt_of_ge (adj k m) t
    exact not_lt_of_ge (sep q u) e
  have eq : (fun k => k ≤ i) = (fun k => k < j) := by
    funext k
    exact propext ⟨fun d => lt_of_le_of_lt d e,
      fun d => le_of_not_gt fun m => not_lt_of_ge (adj k m) d⟩
  rw [band_right,bandSign,rightPulse,leftPulse,eq,propext (iff_of_false p s)]

end Xinghan.Plane
