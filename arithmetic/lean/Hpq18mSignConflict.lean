import Mathlib

private theorem bit_double : ∀ a : ZMod 2, a+a = 0 := by decide

private theorem bit_diff : ∀ a b : ZMod 2, a ≠ b → a = b + 1 := by decide

private theorem bit_ne : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide

private theorem bit_weight (T A : Finset ℕ) (w : ℕ → ℕ) (s : ℕ → ZMod 2)
    (h : ∀ e ∈ T, w e ∈ A) :
    (∑ e ∈ T, s (w e)) = ∑ i ∈ A, ((T.filter (fun e => w e = i)).card : ZMod 2) * s i := by
  calc
    _ = ∑ e ∈ T, ∑ i ∈ A, if w e = i then s i else 0 := by
      refine Finset.sum_congr rfl fun e he => ?_
      simp [h e he]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

private theorem bit_syndrome (T : Finset ℕ) (u v : ℕ → ℕ) (b : ℕ → ZMod 2)
    (bad : ¬ ∃ s : ℕ → ZMod 2, ∀ e ∈ T, s (u e) + s (v e) = b e)
    (g : T → ℕ → ZMod 2) (hg : ∀ e i : T,
       g e (u i) + g e (v i) = b i + if e = i then 1 else 0) :
    (∀ s : ℕ → ZMod 2, (∑ e ∈ T, (s (u e) + s (v e))) - ∑ e ∈ T, b e = 1) ∧
    T.card ≤ (T.image u ∪ T.image v).card := by
  classical
  have nt : T.Nonempty := by
    by_contra h
    exact bad ⟨0,fun i hi => (h ⟨i,hi⟩).elim⟩
  obtain ⟨x,hx⟩ := nt
  let V := T.image u ∪ T.image v
  have U (i : T) : u i ∈ V := Finset.mem_union_left _ (Finset.mem_image_of_mem _ i.property)
  have W (i : T) : v i ∈ V := Finset.mem_union_right _ (Finset.mem_image_of_mem _ i.property)
  let z := u x
  have hz : z ∈ V := U ⟨x,hx⟩
  let F (c : T → ZMod 2) (j : ℕ) := ∑ e : T, c e * (g e j - g e z + 1)
  have root (c : T → ZMod 2) : F c z = ∑ e : T, c e := by simp [F]
  have eval (c : T → ZMod 2) (i : T) :
      F c (u i) + F c (v i) = (∑ e : T, c e) * b i + c i := by
    unfold F
    rw [← Finset.sum_add_distrib,Finset.sum_mul]
    calc
      _ = ∑ e : T, (c e * b i + if e = i then c e else 0) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        have he : g e (u i) - g e z + 1 + (g e (v i) - g e z + 1) =
            b i + if e = i then 1 else 0 := by
          rw [← hg e i]
          linear_combination bit_double 1 - bit_double (g e z)
        rw [← mul_add,he,mul_add]
        by_cases a : e = i <;> simp [a]
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  constructor
  · intro s
    apply bit_ne
    intro h
    let c (i : T) := s (u i) + s (v i) - b i
    have hc : (∑ i : T, c i) = 0 := by
      rw [← Finset.sum_sub_distrib,← Finset.sum_coe_sort T] at h
      exact h
    apply bad
    refine ⟨fun j => s j - F c j,fun i hi => ?_⟩
    have e := eval c ⟨i,hi⟩
    rw [hc,zero_mul,zero_add] at e
    change F c (u i) + F c (v i) = s (u i) + s (v i) - b i at e
    linear_combination -e
  · let G (c : T → ZMod 2) (j : V) := F c j
    have inj : Function.Injective G := by
      intro c d hcd
      have eq (j : ℕ) (hj : j ∈ V) : F c j = F d j := congrFun hcd ⟨j,hj⟩
      have total := eq z hz
      rw [root,root] at total
      funext i
      have h1 := eval c i
      rw [eq _ (U i),eq _ (W i),eval,total] at h1
      exact (add_left_cancel h1).symm
    have sz := Fintype.card_le_of_injective G inj
    simp only [Fintype.card_fun,Fintype.card_coe,ZMod.card] at sz
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp sz

theorem Conjectures.Goldbach.Hpq18mSignConflict : (by
  classical
  exact
    ∀ (E : Finset ℕ) (u v : ℕ → ℕ) (b : ℕ → ZMod 2),
    let oddSet := fun T : Finset ℕ =>
      (∑ e ∈ T, b e) = 1 ∧
      ∀ i : ℕ, Even ((T.filter (fun e => u e = i)).card + (T.filter (fun e => v e = i)).card)

    ((¬ ∃ s : ℕ → ZMod 2, ∀ e ∈ E, s (u e) + s (v e) = b e) ↔
     (∃ T ⊆ E, oddSet T ∧ T.card ≤ (E.image u ∪ E.image v).card))) := by
  classical
  intro E u v b oddSet
  constructor
  · intro bad
    let D := E.powerset.filter fun T => ¬ ∃ s : ℕ → ZMod 2, ∀ e ∈ T, s (u e) + s (v e) = b e
    have nd : D.Nonempty := ⟨E,Finset.mem_filter.mpr ⟨by simp,bad⟩⟩
    obtain ⟨T,ht,hmin⟩ := Finset.exists_min_image D Finset.card nd
    obtain ⟨hsub,hbad⟩ := Finset.mem_filter.mp ht
    have hs := Finset.mem_powerset.mp hsub
    have one (e : T) : ∃ s : ℕ → ZMod 2, ∀ i : T,
        s (u i) + s (v i) = b i + if e = i then 1 else 0 := by
      have sol : ∃ s : ℕ → ZMod 2, ∀ i ∈ T.erase e.val, s (u i) + s (v i) = b i := by
        by_contra hn
        exact (Finset.card_erase_lt_of_mem e.property).not_ge (hmin _
          (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hs),hn⟩))
      obtain ⟨s,h⟩ := sol
      refine ⟨s,fun i => ?_⟩
      by_cases he : e = i
      · subst i
        simp only [ite_true]
        apply bit_diff
        intro hsat
        apply hbad
        refine ⟨s,fun j hj => ?_⟩
        by_cases he : j = e.val
        · exact he.symm ▸ hsat
        exact h _ (Finset.mem_erase.mpr ⟨he,hj⟩)
      · rw [ite_eq_right he, add_zero]
        exact h i (Finset.mem_erase.mpr ⟨fun eq => he (Subtype.ext eq.symm),i.property⟩)
    choose g hg using one
    obtain ⟨syndrome,sz⟩ := bit_syndrome T u v b hbad g hg
    have h0 := syndrome (fun _ => 0)
    simp only [add_zero,Finset.sum_const_zero,zero_sub] at h0
    have hb : (∑ e ∈ T, b e) = 1 := bit_ne _ (by intro h; rw [h,neg_zero] at h0; exact zero_ne_one h0)
    refine ⟨T,hs,⟨hb,?_⟩,sz.trans (Finset.card_le_card
      (Finset.union_subset_union (Finset.image_mono u hs) (Finset.image_mono v hs)))⟩
    intro i
    have h := syndrome (fun j => if j = i then 1 else 0)
    rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,hb] at h
    apply ZMod.natCast_eq_zero_iff_even.mp
    rw [Nat.cast_add]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at h
    exact (sub_eq_iff_eq_add.mp h).trans (bit_double 1)
  · rintro ⟨T,hs,⟨ht,he⟩,_⟩ ⟨s,h⟩
    let V := T.image u ∪ T.image v
    have eq : (∑ i ∈ T, b i) = ∑ i ∈ T, (s (u i) + s (v i)) :=
      Finset.sum_congr rfl fun i hi => (h i (hs hi)).symm
    rw [ht,Finset.sum_add_distrib,
      bit_weight T V u s (fun i hi => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)),
      bit_weight T V v s (fun i hi => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)),
      ← Finset.sum_add_distrib] at eq
    apply one_ne_zero (α := ZMod 2)
    refine eq.trans (Finset.sum_eq_zero fun i _ => ?_)
    have hi := ZMod.natCast_eq_zero_iff_even.mpr (he i)
    rw [Nat.cast_add] at hi
    rw [← add_mul,hi,zero_mul]

