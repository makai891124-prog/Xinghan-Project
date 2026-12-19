import Mathlib

theorem Conjectures.Goldbach.Hpz52aCompress : (by
  classical
  exact
    ∀ (S J : Finset ℕ) (a c : ℕ → ℝ) (M : ℕ → ℕ → ℝ),
      (∀ i ∈ S, 0 ≤ c i) →
      ∃ T ⊆ S, T.card ≤ J.card ∧ ∃ b : ℕ → ℝ,
        (∀ i ∈ T, 0 < a i * b i) ∧
        (∀ j ∈ J, (∑ i ∈ T, b i * M i j) = ∑ i ∈ S, a i * M i j) ∧
        (∑ i ∈ T, c i * |b i|) ≤ ∑ i ∈ S, c i * |a i|) := by
  classical
  intro S J a c M hc
  let sig (i : ℕ) : ℝ := if 0 ≤ a i then 1 else -1
  let v (i : ℕ) : ↥J → ℝ := fun j => sig i * M i j
  let Val (P : Finset ℕ) (x : ℕ → ℝ) : ↥J → ℝ := ∑ i ∈ P, x i • v i
  let Cost (P : Finset ℕ) (x : ℕ → ℝ) : ℝ := ∑ i ∈ P, c i * x i
  have hdep (P : Finset ℕ) (hp : J.card < P.card) :
      ∃ z : ℕ → ℝ, Val P z = 0 ∧ ∃ i ∈ P, z i ≠ 0 := by
    let W (i : ↥P) := v i
    have hni : ¬ LinearIndependent ℝ W := by
      intro hli
      have h : P.card ≤ J.card := by
        simpa [Module.finrank_fintype_fun_eq_card] using hli.fintype_card_le_finrank
      exact (not_le_of_gt hp) h
    obtain ⟨zz,hzz,hnez⟩ := Fintype.not_linearIndependent_iff.mp hni
    let z (i : ℕ) : ℝ := if hi : i ∈ P then zz ⟨i,hi⟩ else 0
    refine ⟨z,?_,?_⟩
    · change (∑ i ∈ P, z i • v i) = 0
      rw [← Finset.sum_attach]
      simpa [z,W] using hzz
    · obtain ⟨i,hi⟩ := hnez
      exact ⟨i,i.2,by simpa [z] using hi⟩
  have hdir (P : Finset ℕ) (hPS : P ⊆ S) (hp : J.card < P.card) :
      ∃ z : ℕ → ℝ, Val P z = 0 ∧ 0 ≤ Cost P z ∧ ∃ i ∈ P, 0 < z i := by
    obtain ⟨z,hz,hnez⟩ := hdep P hp
    let z' (i : ℕ) := -z i
    have hz' : Val P z' = 0 := by
      simp only [Val,z',neg_smul,Finset.sum_neg_distrib]
      change -(Val P z) = 0
      rw [hz,neg_zero]
    have hzC : Cost P z' = -Cost P z := by
      simp only [Cost,z',mul_neg,Finset.sum_neg_distrib]
    have hpos (q : ℕ → ℝ) (hq : 0 < Cost P q) : ∃ i ∈ P, 0 < q i := by
      by_contra! hn
      have hle : Cost P q ≤ 0 :=
        Finset.sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hc i (hPS hi)) (hn i hi)
      exact (not_lt_of_ge hle) hq
    rcases lt_trichotomy (Cost P z) 0 with h | h | h
    · have hp' : 0 < Cost P z' := by rw [hzC]; linarith
      exact ⟨z',hz',hp'.le,hpos z' hp'⟩
    · obtain ⟨i,hi,hi0⟩ := hnez
      rcases lt_or_gt_of_ne hi0 with hn | hp
      · refine ⟨z',hz',?_,i,hi,?_⟩
        · rw [hzC,h,neg_zero]
        · exact neg_pos.mpr hn
      · exact ⟨z,hz,by rw [h],i,hi,hp⟩
    · exact ⟨z,hz,h.le,hpos z h⟩

  have hreduce (P : Finset ℕ) : P ⊆ S → ∀ x : ℕ → ℝ, (∀ i ∈ P, 0 < x i) →
      ∃ Q ⊆ P, Q.card ≤ J.card ∧ ∃ y : ℕ → ℝ,
        (∀ i ∈ Q, 0 < y i) ∧ Val Q y = Val P x ∧ Cost Q y ≤ Cost P x := by
    refine Finset.strongInductionOn P ?_
    intro P ih hPS x hx
    by_cases hsize : P.card ≤ J.card
    · exact ⟨P,Finset.Subset.rfl,hsize,x,hx,rfl,le_rfl⟩
    · obtain ⟨z,hz,hcost,i,hi,hzi⟩ := hdir P hPS (lt_of_not_ge hsize)
      let Pos := P.filter (fun i => 0 < z i)
      have hPos : Pos.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hzi⟩⟩
      obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image Pos (fun i => x i/z i) hPos
      obtain ⟨hjP,hzj⟩ := Finset.mem_filter.mp hj
      let t := x j/z j
      have ht : 0 < t := div_pos (hx j hjP) hzj
      let x' (i : ℕ) := x i-t*z i
      have hx'n (i : ℕ) (hi : i ∈ P) : 0 ≤ x' i := by
        apply sub_nonneg.mpr
        by_cases h : 0 < z i
        · exact (le_div_iff₀ h).mp (hmin i (Finset.mem_filter.mpr ⟨hi,h⟩))
        · exact (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt h)).trans (hx i hi).le
      have hzero : x' j = 0 := by
        dsimp [x',t]
        field_simp
        ring
      let P' := P.filter (fun i => 0 < x' i)
      have hsub : P' ⊆ P := Finset.filter_subset _ _
      have hnot : j ∉ P' := fun h => by
        have hh := (Finset.mem_filter.mp h).2
        rw [hzero] at hh
        exact (lt_irrefl _) hh
      have hss : P' ⊂ P := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
        intro he
        exact hnot (he.symm ▸ hjP)
      have hx'0 (i : ℕ) (hi : i ∈ P) (hn : i ∉ P') : x' i = 0 := by
        apply le_antisymm _ (hx'n i hi)
        apply le_of_not_gt
        exact fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩)
      have hvsub : Val P' x' = Val P x' :=
        Finset.sum_subset hsub (fun i hi hn => by simp [hx'0 i hi hn])
      have hcsub : Cost P' x' = Cost P x' :=
        Finset.sum_subset hsub (fun i hi hn => by simp [hx'0 i hi hn])
      have hv : Val P x' = Val P x := by
        calc
          _ = ∑ i ∈ P, (x i • v i - t • (z i • v i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [x',sub_smul,mul_smul]
          _ = Val P x - t • Val P z := by
            simp only [Val,Finset.sum_sub_distrib,Finset.smul_sum]
          _ = _ := by rw [hz,smul_zero,sub_zero]
      have hco : Cost P x' ≤ Cost P x := by
        calc
          _ = Cost P x - t * Cost P z := by
            dsimp only [Cost]
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [x']
            ring
          _ ≤ _ := sub_le_self _ (mul_nonneg ht.le hcost)
      obtain ⟨Q,hQP,hQ,y,hy,hyv,hyc⟩ :=
        ih P' hss (hsub.trans hPS) x' (fun i hi => (Finset.mem_filter.mp hi).2)
      exact ⟨Q,hQP.trans hsub,hQ,y,hy,hyv.trans (hvsub.trans hv),
        hyc.trans (hcsub.le.trans hco)⟩
  let P := S.filter (fun i => a i ≠ 0)
  have hPS : P ⊆ S := Finset.filter_subset _ _
  let x (i : ℕ) := |a i|
  obtain ⟨Q,hQP,hcard,y,hy,hyv,hyc⟩ :=
    hreduce P hPS x (fun i hi => abs_pos.mpr (Finset.mem_filter.mp hi).2)
  let b (i : ℕ) := sig i*y i
  have habs (i : ℕ) : x i*sig i = a i := by
    by_cases h : 0 ≤ a i
    · simp [x,sig,h,abs_of_nonneg h]
    · simp [x,sig,h,abs_of_neg (lt_of_not_ge h)]
  have hsig (i : ℕ) : a i*sig i = x i := by
    by_cases h : 0 ≤ a i
    · simp [x,sig,h,abs_of_nonneg h]
    · simp [x,sig,h,abs_of_neg (lt_of_not_ge h)]
  have hsigabs (i : ℕ) : |sig i| = 1 := by by_cases h : 0 ≤ a i <;> simp [sig,h]
  have ha0 (i : ℕ) (hi : i ∈ S) (hn : i ∉ P) : a i = 0 := by
    by_contra h
    exact hn (Finset.mem_filter.mpr ⟨hi,h⟩)
  have hEval (R : Finset ℕ) (d : ℕ → ℝ) (j : ↥J) :
      (Val R d) j = ∑ i ∈ R, d i*(sig i*M i j) := by
    simp only [Val,v,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine ⟨Q,hQP.trans hPS,hcard,b,?_,?_,?_⟩
  · intro i hi
    change 0 < a i * (sig i * y i)
    rw [← mul_assoc, hsig]
    exact mul_pos (abs_pos.mpr (Finset.mem_filter.mp (hQP hi)).2) (hy i hi)
  · intro j hj
    let jj : ↥J := ⟨j,hj⟩
    have he := congrArg (fun g : ↥J → ℝ => g jj) hyv
    rw [hEval,hEval] at he
    calc
      _ = ∑ i ∈ Q, y i * (sig i * M i j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [b]
        ring
      _ = ∑ i ∈ P, x i * (sig i * M i j) := he
      _ = ∑ i ∈ P, a i * M i j := by
        exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc,habs]
      _ = _ := Finset.sum_subset hPS (fun i hi hn => by simp [ha0 i hi hn])
  · have hcost0 : Cost P x = ∑ i ∈ S, c i * |a i| :=
      Finset.sum_subset hPS (fun i hi hn => by simp [x,ha0 i hi hn])
    calc
      _ = Cost Q y := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [b,abs_mul,hsigabs,abs_of_pos (hy i hi)]
      _ ≤ Cost P x := hyc
      _ = _ := hcost0

