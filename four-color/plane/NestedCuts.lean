import RimConnection

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}
variable {B F : I → Bool}

def priorVisit (z : DiskOrder P) (i : I) := (visits z).symm i

lemma prior_turn (z : DiskOrder P) (i : I) : Turn P (priorVisit z i) i := by
  have t := turn_visits z (priorVisit z i)
  rwa [priorVisit,Equiv.apply_symm_apply] at t

lemma prior_shuts (z : DiskOrder P) (i : I) : shuts P i ↔ priorVisit z i < i := by
  have t := prior_turn z i
  rcases t with t|⟨m,q,r⟩
  · exact iff_of_true (hop_end t) t.lt
  · exact iff_of_false r (not_lt_of_ge (wrap_le z m q))

/-- Other positions whose height can see the incoming bit at i.
    A return from the last visit to the first is included. -/
def seesBit (z : DiskOrder P) (i j : I) :=
  (priorVisit z i < j ∧ j < i) ∨ (i < j ∧ j ≤ priorVisit z i)

lemma sees_ne {z : DiskOrder P} (t : seesBit z i j) : i ≠ j := by
  rcases t with v|v
  · exact v.2.ne.symm
  · exact v.1.ne

lemma sees_trans (z : DiskOrder P) (e : seesBit z i j) (f : seesBit z j k) :
    seesBit z i k := by
  have q := z.eqv.symm (turn_same (prior_turn z j))
  rcases prior_turn z i with t|⟨t,b,c⟩
  · have a : priorVisit z i < j ∧ j < i := e.resolve_right fun m =>
      not_lt_of_ge m.2 (t.lt.trans m.1)
    have p := inner_whole z t q ⟨a.2,not_le_of_gt a.1⟩
    have r := lt_of_not_ge p.2
    left
    rcases f with v|v
    · exact ⟨r.trans v.1,v.2.trans a.2⟩
    · exact ⟨a.1.trans v.1,lt_of_le_of_lt v.2 p.1⟩
  · have a : i < j ∧ j ≤ priorVisit z i := e.resolve_left fun m =>
      not_lt_of_ge (wrap_le z t b) (m.1.trans m.2)
    have p := outer_whole z t b c q ⟨a.2,not_lt_of_ge a.1.le⟩
    right
    rcases f with v|v
    · exact ⟨lt_of_le_of_lt (le_of_not_gt p.2) v.1,v.2.le.trans a.2⟩
    · exact ⟨a.1.trans v.1,v.2.trans p.1⟩

theorem free_incoming (z : DiskOrder P) {S : Finset I} (h : S.Nonempty) :
    ∃ i ∈ S, ∀ j ∈ S, ¬seesBit z i j := by
  let U := fun i => Finset.univ.filter (seesBit z i)
  obtain ⟨i,m,t⟩ := Finset.exists_min_image S (fun i => (U i).card) h
  refine ⟨i,m,?_⟩
  intro j s e
  have l : U j ⊆ U i := fun _ k => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,sees_trans z e (Finset.mem_filter.mp k).2⟩
  have d := Finset.card_lt_card ((Finset.ssubset_iff_of_subset l).mpr
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,
      fun r => sees_ne (Finset.mem_filter.mp r).2 rfl⟩)
  exact not_lt_of_ge (t j s) d

end Xinghan.Plane
