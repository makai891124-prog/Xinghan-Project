import TurnSum

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}
variable {B F : I → Bool}

lemma flag_range (b : Bool) : 0 ≤ flagValue b ∧ flagValue b ≤ 1 := by
  cases b <;> decide

lemma height_adjacent (B F : I → Bool) (e : nextTo i j) :
    beforeHeight B F j = beforeHeight B F i + flagValue (F i) - flagValue (B i) := by
  have q (G : I → Bool) :
      (∑ k, if k < j then flagValue (G k) else 0) =
        (∑ k, if k < i then flagValue (G k) else 0) + flagValue (G i) := by
    apply sub_eq_iff_eq_add'.mp
    rw [←Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [e.1]
    · intro k _ m
      have t : k < j ↔ k < i :=
        ⟨fun p => lt_of_le_of_ne (le_of_not_gt fun d => not_lt_of_ge (e.2 _ d) p) m,
          fun p => p.trans e.1⟩
      simp [t]
  rw [beforeHeight,beforeHeight,q F,q B]
  omega

lemma before_start (B F : I → Bool) (h : ∀ k, ¬ k < i) : beforeHeight B F i = 0 := by
  simp [beforeHeight,h]

lemma previous_place (i : I) : (∀ k, ¬k < i) ∨ ∃ j, nextTo j i := by
  by_cases h : ∃ k, k < i
  · right
    let S := Finset.univ.filter (· < i)
    obtain ⟨k,t⟩ := h
    have m : S.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩⟩
    exact ⟨_,(Finset.mem_filter.mp (Finset.max'_mem _ m)).2,fun v r =>
      le_of_not_gt fun d => not_lt_of_ge (Finset.le_max' S v
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩)) r⟩
  · exact .inl (not_exists.mp h)

/-- Whenever the product is nonzero, incoming marks spend only units
    that were already present before the visit. -/
lemma strict_height (m : signatureWeight B F ≠ 0) (i : I) :
    flagValue (B i) ≤ beforeHeight B F i := by
  induction i using (Finite.wellFounded_of_trans_of_irrefl ((· < ·) : I → I → Prop)).induction with
  | h i ih =>
    have e : 0 ≤ beforeHeight B F i := by
      rcases previous_place i with e|⟨k,t⟩
      · exact (before_start _ _ e).ge
      rw [height_adjacent _ _ t]
      have d := ih k t.1
      have q := flag_range (F k)
      omega
    have y : localFactor B F i ≠ 0 := Finset.prod_ne_zero_iff.mp m i (Finset.mem_univ _)
    cases t : B i with
    | false => exact e
    | true =>
      rw [localFactor,ite_eq_left t] at y
      change 1 ≤ beforeHeight B F i
      omega

def incidenceGrid (B F : I → Bool) (i j : I) := i < j ∧ F i = true ∧ B j = true

lemma incoming_grid (m : signatureWeight B F ≠ 0) (i : I) :
    shuts (incidenceGrid B F) i ↔ B i = true := by
  refine ⟨fun ⟨_,_,t⟩ => t.2.2,?_⟩
  intro p
  by_contra d
  have h := strict_height m i
  have q : (∑ k, if k < i then flagValue (F k) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases a : k < i
    · have r : F k ≠ true := fun s => d ⟨k,a,a,s,p⟩
      simp [a,flagValue,r]
    · exact ite_eq_right a
  have e : (0 : ℤ) ≤ ∑ k, if k < i then flagValue (B k) else 0 :=
    Finset.sum_nonneg fun _ _ => by split; exact (flag_range _).1; exact le_rfl
  rw [beforeHeight,q,p] at h
  change 1 ≤ _ at h
  omega

end Xinghan.Plane
