import StrictHeight

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}
variable {B F : I → Bool}

/-- Every outgoing mark has a later incoming mark, but this relation
    records only incidence. No choice of disjoint partners is needed. -/
lemma outgoing_grid (z : DiskOrder P) (m : signatureWeight B (passed z B) ≠ 0) (i : I) :
    opens (incidenceGrid B (passed z B)) i ↔ passed z B i = true := by
  refine ⟨fun ⟨_,_,t⟩ => t.2.1,?_⟩
  intro p
  by_contra d
  let F := passed z B
  have h := strict_height m i
  have eq : (∑ k, flagValue (F k)) = ∑ k, flagValue (B k) :=
    Equiv.sum_comp (visits z) (fun k => flagValue (B k))
  have split (G : I → Bool) :
      (∑ k, flagValue (G k)) =
      (∑ k, if k < i then flagValue (G k) else 0) + flagValue (G i) +
      ∑ k, if i < k then flagValue (G k) else 0 := by
    have one : (∑ k : I, if k = i then flagValue (G k) else 0) = flagValue (G i) := by
      rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _)]
    conv_rhs => lhs; rhs; rw [←one]
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rcases lt_trichotomy k i with a|a|a
    · simp [a,a.ne,not_lt_of_ge a.le]
    · simp [a]
    · simp [a,a.ne.symm,not_lt_of_ge a.le]
  have s : (∑ k, if i < k then flagValue (B k) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases a : i < k
    · have r : B k ≠ true := fun t => d ⟨k,a,a,p,t⟩
      simp [a,flagValue,r]
    · exact ite_eq_right a
  have t : (0 : ℤ) ≤ ∑ k, if i < k then flagValue (F k) else 0 :=
    Finset.sum_nonneg fun _ _ => by split; exact (flag_range _).1; exact le_rfl
  have q : flagValue (F i) = 1 := ite_eq_left p
  rw [split F,split B,s,q] at eq
  change flagValue (B i) ≤ beforeHeight B F i at h
  unfold beforeHeight at h
  omega

def exactFlags (B F : I → Bool) : Prop :=
  (∀ i, shuts (incidenceGrid B F) i ↔ B i = true) ∧
  (∀ i, opens (incidenceGrid B F) i ↔ F i = true) ∧
  (∑ i, flagValue (F i)) = ∑ i, flagValue (B i)

lemma marks_exist (z : DiskOrder P) (h : signatureWeight B (passed z B) ≠ 0) :
    exactFlags B (passed z B) := ⟨incoming_grid h,outgoing_grid z h,
    Equiv.sum_comp (visits z) (fun i => flagValue (B i))⟩

lemma transported_grid (h : exactFlags B F) (z : DiskOrder Q) (e : Resonates (incidenceGrid B F) Q) :
    F = passed z B := by
  funext i
  have r := (h.2.1 i).symm.trans ((transfer_flags z e (turn_visits z i)).trans (h.1 _))
  exact Bool.eq_iff_iff.mpr r

end Xinghan.Plane
