import Mathlib

private noncomputable def wt (a b : ℕ) : ℝ := 1 / (Nat.choose (a+b) a : ℝ)

private lemma stepWt (a b : ℕ) : (a+1 : ℕ) * wt a b =
    ((a+1+b : ℕ) : ℝ) * wt (a+1) b := by
  have h := Nat.add_one_mul_choose_eq (a+b) a
  have e : a+1+b = a+b+1 := by omega
  unfold wt
  rw [e]
  have h₁ : ((a+b).choose a : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero (by omega : a ≤ a+b)
  have h₂ : ((a+b+1).choose (a+1) : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero (by omega : a+1 ≤ a+b+1)
  field_simp
  exact_mod_cast (by nlinarith [h] : (a+1) * (a+b+1).choose (a+1) = (a+b).choose a * (a+b+1))

private lemma colWt (U A B : Finset ℕ) (ha : A ⊆ U) (hb : B ⊆ U)
    (hd : Disjoint A B) (hn : A.Nonempty) :
    (∑ x ∈ U, if x ∈ B then 0 else wt (A.erase x).card B.card) = U.card * wt A.card B.card := by
  classical
  have indicator (S : Finset ℕ) (hs : S ⊆ U) (r : ℝ) :
      (∑ x ∈ U, if x ∈ S then r else 0) = S.card * r := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hs]
    simp
  calc
    _ = ∑ x ∈ U, (wt A.card B.card + (if x ∈ A then wt (A.card-1) B.card - wt A.card B.card else 0) -
        (if x ∈ B then wt A.card B.card else 0)) := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases h : x ∈ A
          · simp [h, Finset.disjoint_left.mp hd h, Finset.card_erase_of_mem h]
          · by_cases k : x ∈ B <;> simp [h, k]
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, indicator A ha, indicator B hb]
      simp only [Finset.sum_const, nsmul_eq_mul]
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hn).ne'
      rw [hk]
      simp only [Nat.succ_sub_one]
      have h := stepWt k B.card
      push_cast at *
      nlinarith

private lemma familyWt {m : ℕ} (U : Finset ℕ) (I : Finset (Fin m)) (A B : Fin m → Finset ℕ)
    (ha : ∀ i ∈ I, A i ⊆ U) (hb : ∀ i ∈ I, B i ⊆ U)
    (hd : ∀ i ∈ I, ∀ j ∈ I, Disjoint (A i) (B j) ↔ i = j) :
    ∑ i ∈ I, wt (A i).card (B i).card ≤ 1 := by
  classical
  by_cases hn : ∀ i ∈ I, (A i).Nonempty
  · by_cases hu : U.Nonempty
    · have row (x : ℕ) (hx : x ∈ U) :
          (∑ i ∈ I, if x ∈ B i then 0 else wt ((A i).erase x).card (B i).card) ≤ 1 := by
        let J := I.filter fun i => x ∉ B i
        have smaller :=  familyWt (U.erase x) J (fun i => (A i).erase x) B
          (by intro i hi y hy; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, ha i (Finset.mem_filter.mp hi).1 (Finset.mem_erase.mp hy).2⟩)
          (by intro i hi y hy; obtain ⟨hi', hxi⟩ := Finset.mem_filter.mp hi; exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hxi hy, hb i hi' hy⟩)
          (by
            intro i hi j hj
            obtain ⟨hj', hxj⟩ := Finset.mem_filter.mp hj
            rw [← hd i (Finset.mem_filter.mp hi).1 j hj']
            simp only [Finset.disjoint_left]
            constructor
            · intro h y hya hyb
              apply h (Finset.mem_erase.mpr ⟨by rintro rfl; exact hxj hyb, hya⟩) hyb
            · intro h y hya
              exact h (Finset.mem_erase.mp hya).2)
        simpa [J, Finset.sum_filter, ite_not] using smaller
      have H : (U.card : ℝ) * (∑ i ∈ I, wt (A i).card (B i).card) ≤ U.card := by
        calc
          _ = ∑ i ∈ I, ∑ x ∈ U, if x ∈ B i then 0 else wt ((A i).erase x).card (B i).card := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i hi => (colWt U _ _ (ha i hi) (hb i hi) ((hd i hi i hi).2 rfl) (hn i hi)).symm
          _ = _ := Finset.sum_comm
          _ ≤ ∑ _x ∈ U, (1 : ℝ) := Finset.sum_le_sum row
          _ = _ := by simp
      have hp : (0 : ℝ) < U.card := by exact_mod_cast Finset.card_pos.mpr hu
      nlinarith
    · have hi : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => hu ((hn i hi).mono (ha i hi))
      simp [hi]
  · push Not at hn
    obtain ⟨j,hj,he⟩ := hn
    have ej : A j = ∅ := by simpa using he
    have eqI : I = {j} := by
      ext i
      simp only [Finset.mem_singleton]
      constructor
      · intro hi
        exact ((hd j hj i hi).1 (by simp [ej])).symm
      · rintro rfl
        exact hj
    simp [eqI, ej, wt]
termination_by U.card
decreasing_by exact Finset.card_erase_lt_of_mem hx

theorem Conjectures.Goldbach.Bollobas1965TwoFamiliesInequality : (letI := Classical.propDecidable;
∀ (m : ℕ) (A B : Fin m → Finset ℕ),
  (∀ i j : Fin m, Disjoint (A i) (B j) ↔ i = j) →
  (∑ i : Fin m, (1 : ℝ) / (Nat.choose ((A i).card + (B i).card) (A i).card : ℝ)) ≤ 1) := by
  classical
  intro m A B hd
  let U := Finset.univ.biUnion fun i => A i ∪ B i
  apply familyWt U Finset.univ A B
  · intro i _ x hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hx⟩
  · intro i _ x hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_right _ hx⟩
  · exact fun i _ j _ => hd i j