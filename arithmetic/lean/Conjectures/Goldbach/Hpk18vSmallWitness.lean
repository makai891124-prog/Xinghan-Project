import Mathlib
import Conjectures.Goldbach.Bollobas1965TwoFamiliesInequality

private theorem sizeViaWeight (m r b : ℕ) (A B : Fin m → Finset ℕ)
    (ha : ∀ i, (A i).card ≤ r) (hb : ∀ i, (B i).card ≤ b)
    (h : (∑ i : Fin m, (1 : ℝ) / (Nat.choose ((A i).card + (B i).card)
      (A i).card : ℝ)) ≤ 1) : m ≤ Nat.choose (r+b) r := by
  have hbound (i : Fin m) :
      Nat.choose ((A i).card + (B i).card) (A i).card ≤ Nat.choose (r+b) r := by
    calc
      _ = Nat.choose ((A i).card + (B i).card) (B i).card := Nat.choose_symm_add
      _ ≤ Nat.choose (r + (B i).card) (B i).card :=
        Nat.choose_le_choose _ (Nat.add_le_add_right (ha i) _)
      _ = Nat.choose (r + (B i).card) r := Nat.choose_symm_add.symm
      _ ≤ _ := Nat.choose_le_choose _ (Nat.add_le_add_left (hb i) _)
  have hsum : (∑ _i : Fin m, (1 : ℝ) / (Nat.choose (r+b) r : ℝ)) ≤ 1 := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
    apply one_div_le_one_div_of_le
    · exact_mod_cast Nat.choose_pos (Nat.le_add_right (A i).card (B i).card)
    · exact_mod_cast hbound i
  have hpos : (0 : ℝ) < (Nat.choose (r+b) r : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right r b)
  have hdiv : (m : ℝ) / (Nat.choose (r+b) r : ℝ) ≤ 1 := by
    simpa [nsmul_eq_mul, div_eq_mul_inv] using hsum
  have hle := (div_le_iff₀ hpos).mp hdiv
  rw [one_mul] at hle
  exact_mod_cast hle

theorem Conjectures.Goldbach.Hpk18vSmallWitness : (by
  classical
  exact
    ∀ (F : Finset (Finset ℕ)) (r b : ℕ), (∀ W ∈ F, W.card ≤ r) →
    let hit := fun (G : Finset (Finset ℕ)) (X : Finset ℕ) =>
      ∀ W ∈ G, (W ∩ X).Nonempty
    ∃ G : Finset (Finset ℕ), G ⊆ F ∧ G.card ≤ Nat.choose (r+b) r ∧
      ∀ X : Finset ℕ, X.card ≤ b → (hit F X ↔ hit G X)) := by
  classical
  intro F r b hr hit
  let good := fun G : Finset (Finset ℕ) =>
    ∀ X : Finset ℕ, X.card ≤ b → (hit F X ↔ hit G X)
  let T := F.powerset.filter good
  have ht : F ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),
    fun _ _ => Iff.rfl⟩
  obtain ⟨G, hg, hmin⟩ := Finset.exists_min_image T Finset.card ⟨F, ht⟩
  obtain ⟨hsub, hgood⟩ := Finset.mem_filter.mp hg
  have hgf := Finset.mem_powerset.mp hsub
  refine ⟨G, hgf, ?_, hgood⟩
  have witnesses : ∀ W : G, ∃ X : Finset ℕ, X.card ≤ b ∧ Disjoint W.val X ∧
      hit (G.erase W.val) X := by
    intro W
    by_contra hw
    have hg' : good (G.erase W.val) := by
      intro X hx
      rw [hgood X hx]
      constructor
      · exact fun h V hv => h V (Finset.mem_erase.mp hv).2
      · intro h V hv
        by_cases he : V = W.val
        · subst V
          exact Finset.not_disjoint_iff_nonempty_inter.mp fun hd => hw ⟨X, hx, hd, h⟩
        · exact h V (Finset.mem_erase.mpr ⟨he, hv⟩)
    have he : G.erase W.val ∈ T := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hgf), hg'⟩
    exact (Nat.not_le.mpr (Finset.card_erase_lt_of_mem W.property)) (hmin _ he)
  choose X hX using witnesses
  let e : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (show Fintype.card G = G.card by simp)).symm
  let A := fun i => (e i).val
  let B := fun i => X (e i)
  have hd : ∀ i j, Disjoint (A i) (B j) ↔ i = j := by
    intro i j
    constructor
    · intro h
      by_contra ne
      have hne : (e i).val ≠ (e j).val := fun h => ne (e.injective (Subtype.ext h))
      have hint := (hX (e j)).2.2 _ (Finset.mem_erase.mpr ⟨hne, (e i).property⟩)
      exact (Finset.not_disjoint_iff_nonempty_inter.mpr hint) h
    · rintro rfl
      exact (hX (e i)).2.1
  exact sizeViaWeight G.card r b A B (fun i => hr _ (hgf (e i).property))
    (fun i => (hX (e i)).1) (Conjectures.Goldbach.Bollobas1965TwoFamiliesInequality _ A B hd)
