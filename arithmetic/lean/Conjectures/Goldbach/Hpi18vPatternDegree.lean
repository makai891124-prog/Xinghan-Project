import Mathlib

private def patEval (c : Finset ℕ → ℚ) (A : Finset ℕ) : ℚ :=
  ∑ B ∈ A.powerset, c B

private def patMix (x : ℕ) (g h : Finset ℕ → ℚ) (B : Finset ℕ) : ℚ :=
  if x ∈ B then h (B.erase x) else g B

private theorem patMixZero (x : ℕ) (g h : Finset ℕ → ℚ) (A : Finset ℕ) (hx : x ∉ A) :
    patEval (patMix x g h) A = patEval g A := by
  refine Finset.sum_congr rfl fun B hB => ?_
  have hxb : x ∉ B := fun hb => hx (Finset.mem_powerset.mp hB hb)
  exact ite_eq_right hxb

private theorem patMixOne (x : ℕ) (g h : Finset ℕ → ℚ) (A : Finset ℕ) (hx : x ∉ A) :
    patEval (patMix x g h) (insert x A) = patEval g A + patEval h A := by
  unfold patEval
  rw [Finset.sum_powerset_insert hx]
  refine congrArg₂ (· + ·) (patMixZero x g h A hx) ?_
  refine Finset.sum_congr rfl fun B hB => ?_
  have hxb : x ∉ B := fun hb => hx (Finset.mem_powerset.mp hB hb)
  simp [patMix, hxb]

private theorem patSplit (P : Finset (Finset ℕ)) (x : ℕ) (A B : Finset (Finset ℕ))
    (ha : A = P.filter (fun U => x ∉ U))
    (hb : B = (P.filter (fun U => x ∈ U)).image (fun U => U.erase x)) :
    (A ∪ B).card + (A ∩ B).card = P.card ∧
    (∀ U ∈ A ∪ B, x ∉ U) ∧
    (∀ U ∈ P, U ∈ A ∨ ∃ V ∈ B, U = insert x V) := by
  have hcard : B.card = (P.filter (fun U => x ∈ U)).card := by
    rw [hb, Finset.card_image_iff]
    intro U hU V hV h
    have hu : x ∈ U := (Finset.mem_filter.mp hU).2
    have hv : x ∈ V := (Finset.mem_filter.mp hV).2
    change U.erase x = V.erase x at h
    exact (Finset.insert_erase hu).symm.trans
      ((congrArg (fun W : Finset ℕ => insert x W) h).trans (Finset.insert_erase hv))
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_union_add_card_inter, hcard, ha, Nat.add_comm]
    exact Finset.card_filter_add_card_filter_not (s := P) (fun U => x ∈ U)
  · intro U hU
    rcases Finset.mem_union.mp hU with h | h
    · rw [ha] at h
      exact (Finset.mem_filter.mp h).2
    · rw [hb] at h
      obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp h
      exact Finset.notMem_erase _ _
  · intro U hU
    by_cases h : x ∈ U
    · right
      refine ⟨U.erase x, ?_, (Finset.insert_erase h).symm⟩
      rw [hb]
      exact Finset.mem_image.mpr ⟨U, Finset.mem_filter.mpr ⟨hU, h⟩, rfl⟩
    · left
      rw [ha]
      exact Finset.mem_filter.mpr ⟨hU, h⟩

private theorem patDeg (x : ℕ) (g h : Finset ℕ → ℚ) (n m : ℕ) (hn : 2*m ≤ n)
    (hg : ∀ U : Finset ℕ, g U ≠ 0 → 2^U.card ≤ n)
    (hh : ∀ U : Finset ℕ, h U ≠ 0 → 2^U.card ≤ m) :
    ∀ U : Finset ℕ, patMix x g h U ≠ 0 → 2^U.card ≤ n := by
  intro U hU
  by_cases hx : x ∈ U
  · rw [patMix, ite_eq_left hx] at hU
    calc
      2 ^ U.card = 2 * 2 ^ (U.erase x).card := by
        rw [← Finset.card_erase_add_one hx, pow_succ']
      _ ≤ 2 * m := Nat.mul_le_mul_left _ (hh _ hU)
      _ ≤ n := hn
  · rw [patMix, ite_eq_right hx] at hU
    exact hg _ hU

private theorem patEnd (P : Finset (Finset ℕ)) (hp : ∅ ∈ P)
    (f c : Finset ℕ → ℚ) (hf : f ∅ = 0)
    (hc : ∀ U : Finset ℕ, c U ≠ 0 → 2^U.card ≤ P.card)
    (he : ∀ U ∈ P, f U = patEval c U) :
    ∀ A ∈ P, f A = ∑ B ∈ A.powerset.filter (fun B => B.Nonempty ∧
      B.card ≤ Nat.log 2 P.card), c B := by
  have hzero : c ∅ = 0 := by
    simpa [patEval] using (he ∅ hp).symm.trans hf
  intro A hA
  rw [he A hA, patEval]
  symm
  apply Finset.sum_filter_of_ne
  intro B _ hB
  refine ⟨Finset.nonempty_iff_ne_empty.mpr ?_, Nat.le_log_of_pow_le (by decide) (hc B hB)⟩
  intro h
  exact hB (h ▸ hzero)

private theorem patCore (I : Finset ℕ) (P : Finset (Finset ℕ))
    (hP : ∀ U ∈ P, U ⊆ I) (f : Finset ℕ → ℚ) :
    ∃ c : Finset ℕ → ℚ, (∀ U : Finset ℕ, c U ≠ 0 → 2^U.card ≤ P.card) ∧
      (∀ U ∈ P, f U = patEval c U) := by
  induction I using Finset.induction_on generalizing P f with
  | empty =>
    refine ⟨fun U => if U = ∅ ∧ ∅ ∈ P then f ∅ else 0, ?_, ?_⟩
    · intro U hu
      change (if U = ∅ ∧ ∅ ∈ P then f ∅ else 0) ≠ 0 at hu
      split at hu
      · rename_i hw
        rw [hw.1, Finset.card_empty, pow_zero]
        exact Finset.card_pos.mpr ⟨∅, hw.2⟩
      · exact (hu rfl).elim
    · intro U hu
      have he : U = ∅ := Finset.Subset.antisymm (hP U hu) (Finset.empty_subset _)
      subst U
      simp [patEval, hu]
  | @insert x I hx ih =>
    let A := P.filter (fun U => x ∉ U)
    let B := (P.filter (fun U => x ∈ U)).image (fun U => U.erase x)
    obtain ⟨hcard, hxU, hcases⟩ := patSplit P x A B rfl rfl
    have hsub : ∀ U ∈ A ∪ B, U ⊆ I := by
      intro U hu y hy
      have hnei : y ≠ x := by
        intro he
        subst y
        exact hxU U hu hy
      apply (Finset.mem_insert.mp (show y ∈ insert x I from ?_)).resolve_left hnei
      rcases Finset.mem_union.mp hu with hv | hv
      · exact hP U (Finset.mem_filter.mp hv).1 hy
      · obtain ⟨V, hvf, rfl⟩ := Finset.mem_image.mp hv
        exact hP V (Finset.mem_filter.mp hvf).1 (Finset.mem_erase.mp hy).2
    have hin : A ∩ B ⊆ A ∪ B := fun _ hu =>
      Finset.mem_union_left _ (Finset.mem_inter.mp hu).1
    have hsmall := Finset.card_le_card hin
    obtain ⟨h, hh, eh⟩ := ih (A ∩ B) (fun U hu => hsub U (hin hu))
      (fun U => f (insert x U) - f U)
    let f₀ := fun U : Finset ℕ => if U ∈ A then f U else f (insert x U) - patEval h U
    obtain ⟨g, hg, eg⟩ := ih (A ∪ B) hsub f₀
    refine ⟨patMix x g h, patDeg x g h P.card (A ∩ B).card (by omega)
      (fun U hu => (hg U hu).trans (by omega)) hh, ?_⟩
    intro U hu
    rcases hcases U hu with ha | ⟨V, hv, rfl⟩
    · have hm : U ∈ A ∪ B := Finset.mem_union_left _ ha
      rw [patMixZero x g h U (hxU U hm), ← eg U hm]
      simp [f₀, ha]
    · have hm : V ∈ A ∪ B := Finset.mem_union_right _ hv
      rw [patMixOne x g h V (hxU V hm), ← eg V hm]
      by_cases ha : V ∈ A
      · rw [← eh V (Finset.mem_inter.mpr ⟨ha, hv⟩)]
        simp only [f₀, ite_eq_left ha]
        ring
      · simp [f₀, ha]

theorem Conjectures.Goldbach.Hpi18vPatternDegree : (by
  classical
  exact
    ∀ (I : Finset ℕ) (P : Finset (Finset ℕ)), ∅ ∈ P → (∀ A ∈ P, A ⊆ I) →
    ∀ f : Finset ℕ → ℚ, f ∅ = 0 →
    ∃ c : Finset ℕ → ℚ, ∀ A ∈ P,
      f A = ∑ B ∈ A.powerset.filter (fun B => B.Nonempty ∧ B.card ≤ Nat.log 2 P.card), c B) := by
  intro I P hp hP f hf
  obtain ⟨c, hc, he⟩ := patCore I P hP f
  exact ⟨c, patEnd P hp f c hf hc he⟩
