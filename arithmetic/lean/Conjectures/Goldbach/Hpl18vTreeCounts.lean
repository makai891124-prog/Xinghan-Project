import Mathlib

private theorem rtLabel {D : Type} [Fintype D] (W H : Finset ℕ) (m : Finset ℕ → ℕ)
    (g : D → Finset ℕ) (hg : ∀ i, g i ⊆ H)
    (hc : ∀ X ∈ H.powerset, (Finset.univ.filter (fun i => g i = X)).card =
      ∑ Y ∈ W.powerset.filter (fun Y => Y ∩ H = X), m Y) :
    ∃ f : D → Finset ℕ, (∀ i, f i ⊆ W) ∧ (∀ i, f i ∩ H = g i) ∧
      ∀ Y ∈ W.powerset, (Finset.univ.filter (fun i => f i = Y)).card = m Y := by
  classical
  let A := fun X : Finset ℕ => Finset.univ.filter (fun i => g i = X)
  let B := fun X : Finset ℕ =>
    (W.powerset.filter (fun Y => Y ∩ H = X)).sigma (fun Y => Finset.range (m Y))
  have eqc (X : Finset ℕ) (hX : X ∈ H.powerset) : Fintype.card ↥(A X) = Fintype.card ↥(B X) := by
    rw [Fintype.card_coe, Fintype.card_coe]
    simpa only [A, B, Finset.card_sigma, Finset.card_range] using hc X hX
  let e := fun X hX => Fintype.equivOfCardEq (eqc X hX)
  have hA (i : D) : i ∈ A (g i) := by simp [A]
  let l : D → (Σ _ : Finset ℕ, ℕ) :=
    fun i => (e (g i) (Finset.mem_powerset.mpr (hg i)) ⟨i, hA i⟩).val
  have hl (X : Finset ℕ) (hX : X ∈ H.powerset) (i : ↥(A X)) :
      l i.val = (e X hX i).val := by
    obtain ⟨i, hi⟩ := i
    have hi' : g i = X := (Finset.mem_filter.mp hi).2
    subst X
    rfl
  have hm (i : D) : l i ∈ B (g i) :=
    (e (g i) (Finset.mem_powerset.mpr (hg i)) ⟨i, hA i⟩).property
  have hp (i : D) : (l i).1 ∈ W.powerset ∧ (l i).1 ∩ H = g i :=
    Finset.mem_filter.mp (Finset.mem_sigma.mp (hm i)).1
  refine ⟨fun i => (l i).1, fun i => Finset.mem_powerset.mp (hp i).1, fun i => (hp i).2, ?_⟩
  intro Y hY
  have hX : Y ∩ H ∈ H.powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
  have ha (i : D) (hi : (l i).1 = Y) : i ∈ A (Y ∩ H) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hi]; exact (hp i).2.symm⟩
  calc
    _ = (Finset.range (m Y)).card := by
      refine Finset.card_bij (fun i _ => (l i).2) ?_ ?_ ?_
      · intro i hi
        have hi' : (l i).1 = Y := (Finset.mem_filter.mp hi).2
        rw [← hi']
        exact (Finset.mem_sigma.mp (hm i)).2
      · intro i hi j hj he
        have hi' : (l i).1 = Y := (Finset.mem_filter.mp hi).2
        have hj' : (l j).1 = Y := (Finset.mem_filter.mp hj).2
        have heq : l i = l j := Sigma.ext (hi'.trans hj'.symm) (heq_of_eq he)
        let u : ↥(A (Y ∩ H)) := ⟨i, ha i hi'⟩
        let v : ↥(A (Y ∩ H)) := ⟨j, ha j hj'⟩
        have huv : e _ hX u = e _ hX v :=
          Subtype.ext ((hl _ hX u).symm.trans (heq.trans (hl _ hX v)))
        exact congrArg Subtype.val ((e _ hX).injective huv)
      · intro k hk
        have hz : (⟨Y, k⟩ : Σ _ : Finset ℕ, ℕ) ∈ B (Y ∩ H) :=
          Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hY, rfl⟩, hk⟩
        obtain ⟨i, hi⟩ := (e _ hX).surjective ⟨_, hz⟩
        have heq : l i.val = ⟨Y, k⟩ := (hl _ hX i).trans (congrArg Subtype.val hi)
        exact ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Sigma.fst heq⟩,
          congrArg (fun z : Σ _ : Finset ℕ, ℕ => z.2) heq⟩
    _ = _ := Finset.card_range _

private theorem rtGlue (U W H A B : Finset ℕ) (hA : A ⊆ U) (hB : B ⊆ W)
    (hH : W ∩ U = H) (he : B ∩ H = A ∩ H) :
    A ∪ B ⊆ U ∪ W ∧ (∀ V : Finset ℕ, V ⊆ U → (A ∪ B) ∩ V = A ∩ V) ∧
    (A ∪ B) ∩ W = B := by
  subst H
  have hs (x : ℕ) : (x ∈ B ∧ x ∈ W ∧ x ∈ U) ↔ (x ∈ A ∧ x ∈ W ∧ x ∈ U) := by
    simpa only [Finset.mem_inter] using Finset.ext_iff.mp he x
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact Finset.mem_union.mpr ((Finset.mem_union.mp hx).imp (@hA x) (@hB x))
  · intro V hV
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨ha | hb, hv⟩
      · exact ⟨ha, hv⟩
      · exact ⟨((hs x).mp ⟨hb, hB hb, hV hv⟩).1, hv⟩
    · exact fun h => ⟨Or.inl h.1, h.2⟩
  · ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨ha | hb, hw⟩
      · exact ((hs x).mpr ⟨ha, hw, hA ha⟩).1
      · exact hb
    · exact fun hb => ⟨Or.inr hb, hB hb⟩

private theorem rtOverlap (W : ℕ → Finset ℕ) (i j : ℕ) (hj : j < i)
    (h : W i ∩ ((Finset.range i).biUnion W) ⊆ W j) :
    W i ∩ ((Finset.range i).biUnion W) = W i ∩ W j := by
  ext x
  constructor
  · exact fun hx => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, h hx⟩
  · intro hx
    obtain ⟨hi, hmem⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨hi, Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, hmem⟩⟩

private theorem rtMargin {D : Type} [Fintype D] (f : D → Finset ℕ) (W H X : Finset ℕ)
    (hf : ∀ i, f i ⊆ W) :
    (Finset.univ.filter (fun i => f i ∩ H = X)).card =
      ∑ Y ∈ W.powerset.filter (fun Y => Y ∩ H = X),
        (Finset.univ.filter (fun i => f i = Y)).card := by
  rw [Finset.sum_card_fiberwise_eq_card_filter Finset.univ
    (W.powerset.filter (fun Y => Y ∩ H = X)) f]
  congr 1
  ext i
  simp [Finset.mem_powerset, hf i]

private theorem rtStart (W : Finset ℕ) (m : Finset ℕ → ℕ) :
    ∃ (D : Type) (_inst : Fintype D), ∃ f : D → Finset ℕ,
      (∀ i, f i ⊆ W) ∧ ∀ Y ∈ W.powerset,
        ((@Finset.univ D _inst).filter (fun i => f i = Y)).card = m Y := by
  let T := W.powerset.sigma fun Y => Finset.range (m Y)
  refine ⟨↥T, inferInstance, fun i => i.val.1, ?_, ?_⟩
  · intro i
    exact Finset.mem_powerset.mp (Finset.mem_sigma.mp i.property).1
  · intro Y hY
    refine Eq.trans ?_ (Finset.card_range (m Y))
    refine Finset.card_bij (fun i _ => i.val.2) ?_ ?_ ?_
    · intro i hi
      have he : i.val.1 = Y := (Finset.mem_filter.mp hi).2
      rw [← he]
      exact (Finset.mem_sigma.mp i.property).2
    · rintro ⟨⟨U, i⟩, _⟩ h₁ ⟨⟨V, j⟩, _⟩ h₂ hij
      have hu : U = Y := (Finset.mem_filter.mp h₁).2
      have hv : V = Y := (Finset.mem_filter.mp h₂).2
      change i = j at hij
      subst U V j
      rfl
    · intro j hj
      refine ⟨⟨⟨Y, j⟩, Finset.mem_sigma.mpr ⟨hY, hj⟩⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

theorem Conjectures.Goldbach.Hpl18vTreeCounts : (by
  classical
  exact
    ∀ (n : ℕ) (W : ℕ → Finset ℕ) (p : ℕ → ℕ), 0 < n →
    (∀ i ∈ Finset.Ico 1 n, p i < i ∧
      W i ∩ ((Finset.range i).biUnion W) ⊆ W (p i)) →
    let S := (Finset.range n).biUnion W
    let J := fun i : ℕ => W i ∩ W (p i)

    let proj := fun (B H X : Finset ℕ) (u : Finset ℕ → ℕ) =>
      ∑ Y ∈ B.powerset.filter (fun Y => Y ∩ H = X), u Y
    ∀ m : ℕ → Finset ℕ → ℕ,
    (∀ i ∈ Finset.Ico 1 n, ∀ X ∈ (J i).powerset,
      proj (W i) (J i) X (m i) = proj (W (p i)) (J i) X (m (p i))) →
    ∃ u : Finset ℕ → ℕ, ∀ i < n, ∀ X ∈ (W i).powerset,
      proj S (W i) X u = m i X) := by
  classical
  intro n W p hn parent S J proj m hsep
  obtain ⟨D, inst, f, hf, hfm⟩ := rtStart (W 0) (m 0)
  let _ : Fintype D := inst
  let U := fun k : ℕ => (Finset.range k).biUnion W
  have hsub : ∀ i k : ℕ, i < k → W i ⊆ U k := fun i k hik _ hx =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hik, hx⟩
  have build : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∃ v : D → Finset ℕ, (∀ a, v a ⊆ U k) ∧ ∀ i < k, ∀ X ∈ (W i).powerset,
        (Finset.univ.filter (fun a => v a ∩ W i = X)).card = m i X := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      refine ⟨f, fun a => (hf a).trans (hsub 0 1 (by decide)), ?_⟩
      intro i hi X hx
      have : i = 0 := by omega
      subst i
      have he : ∀ a, f a ∩ W 0 = f a := fun a => Finset.inter_eq_left.mpr (hf a)
      simp only [he]
      exact hfm X hx
    | succ k hk ih =>
      intro hkn
      obtain ⟨v, hv, hvm⟩ := ih (by omega)
      have hki : k ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hk, hkn⟩
      obtain ⟨hp, ho⟩ := parent k hki
      have hj : W k ∩ U k = J k := rtOverlap W k (p k) hp ho
      have hjp : J k ⊆ W (p k) := Finset.inter_subset_right
      have hc : ∀ X ∈ (J k).powerset,
          (Finset.univ.filter (fun a => v a ∩ J k = X)).card =
          ∑ Y ∈ (W k).powerset.filter (fun Y => Y ∩ J k = X), m k Y := by
        intro X hx
        have he := rtMargin (fun a => v a ∩ W (p k)) (W (p k)) (J k) X
          (fun _ => Finset.inter_subset_right)
        simp only [Finset.inter_assoc, Finset.inter_eq_right.mpr hjp] at he
        refine he.trans (Eq.trans ?_ (hsep k hki X hx).symm)
        exact Finset.sum_congr rfl fun Y hy => hvm _ hp Y (Finset.mem_filter.mp hy).1
      obtain ⟨w, hw, ha, hwm⟩ := rtLabel (W k) (J k) (m k) (fun a => v a ∩ J k)
        (fun _ => Finset.inter_subset_right) hc
      have hg := fun a => rtGlue (U k) (W k) (J k) (v a) (w a) (hv a) (hw a) hj (ha a)
      refine ⟨fun a => v a ∪ w a, ?_, ?_⟩
      · intro a
        have he : U (k+1) = U k ∪ W k := by
          unfold U
          rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        rw [he]
        exact (hg a).1
      · intro i hi X hx
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · have he : ∀ a, (v a ∪ w a) ∩ W i = v a ∩ W i :=
            fun a => (hg a).2.1 _ (hsub i k hlt)
          simp only [he]
          exact hvm i hlt X hx
        · have he : ∀ a, (v a ∪ w a) ∩ W i = w a := fun a => (hg a).2.2
          simp only [he]
          exact hwm X hx
  obtain ⟨v, hv, hvm⟩ := build n hn le_rfl
  refine ⟨fun Y => (Finset.univ.filter (fun a => v a = Y)).card, ?_⟩
  intro i hi X hx
  exact (rtMargin v S (W i) X hv).symm.trans (hvm i hi X hx)
