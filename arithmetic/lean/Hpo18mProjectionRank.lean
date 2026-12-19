import Mathlib

theorem Conjectures.Goldbach.Hpo18mProjectionRank : (by
  classical
  exact
    ∀ (S : Finset ℤ) (w : ℤ → ℝ) (n d : ℕ) (B : Fin n → Finset ℤ),
      (∀ x ∈ S, 0 < w x) →
      let G := Matrix.of (fun i j : Fin n × Fin d =>
        ∑ x ∈ S ∩ (B i.1 ∩ B j.1), w x * (x : ℝ)^(i.2.val+j.2.val))
      G.rank ≤ S.card ∧
        ((G.rank = S.card) ↔
          (∀ c : ℤ → ℝ, (∀ i : Fin n, ∀ k : Fin d,
            (∑ x ∈ S ∩ B i, c x * (x : ℝ)^k.val) = 0) → ∀ x ∈ S, c x = 0))) := by
  classical
  intro S w n d B hw G
  let A : Matrix (Fin n × Fin d) S ℝ := Matrix.of fun i x =>
    if (x : ℤ) ∈ B i.1 then ((x : ℤ) : ℝ)^i.2.val else 0
  let D : Matrix S S ℝ := Matrix.diagonal fun x => Real.sqrt (w x)
  have sumInter (T : Finset ℤ) (u : ℤ → ℝ) :
      (∑ x ∈ S ∩ T, u x) = ∑ x : S, if (x : ℤ) ∈ T then u x else 0 := by
    have he : S ∩ T = S.filter (fun x => x ∈ T) := by ext; simp
    rw [he, Finset.sum_filter, ← Finset.sum_coe_sort S]
  have fact : G = (A * D) * (A * D).conjTranspose := by
    ext i j
    dsimp only [G,Matrix.of_apply]
    rw [sumInter, Matrix.mul_apply]
    refine Finset.sum_congr rfl ?_
    intro x hx
    simp only [Matrix.conjTranspose_apply, D, Matrix.mul_diagonal, star_trivial,
      A, Matrix.of_apply, Finset.mem_inter, pow_add]
    by_cases hi : (x : ℤ) ∈ B i.1 <;> by_cases hj : (x : ℤ) ∈ B j.1 <;> simp [hi,hj]
    rw [show w x * (((x : ℤ) : ℝ)^i.2.val * ((x : ℤ) : ℝ)^j.2.val) =
      Real.sqrt (w x)^2 * (((x : ℤ) : ℝ)^i.2.val * ((x : ℤ) : ℝ)^j.2.val)
        by rw [Real.sq_sqrt (hw x x.property).le]]
    ring
  have hd : D.det ≠ 0 := by
    rw [show D = Matrix.diagonal (fun x : S => Real.sqrt (w x)) from rfl, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun x _ => (Real.sqrt_pos.mpr (hw x x.property)).ne')
  have rankEq : G.rank = A.rank := by
    rw [fact, Matrix.rank_self_mul_conjTranspose, Matrix.rank_mul_eq_left_of_det_ne_zero D A hd]
  have height := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at height
  change A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = S.card at height
  have full : A.rank = S.card ↔ ∀ v : S → ℝ, A.mulVecLin v = 0 → v = 0 := by
    rw [← LinearMap.ker_eq_bot', ← Submodule.finrank_eq_zero]
    omega
  have coord (c : ℤ → ℝ) (i : Fin n) (k : Fin d) :
      A.mulVecLin (fun x : S => c x) (i,k) = ∑ x ∈ S ∩ B i, c x * (x:ℝ)^k.val := by
    rw [sumInter]
    change (∑ x : S, A (i,k) x * c x) = _
    refine Finset.sum_congr rfl ?_
    intro x _
    by_cases h : (x : ℤ) ∈ B i <;> simp [A,h,mul_comm]
  rw [rankEq,full]
  refine ⟨by omega,?_,?_⟩
  · intro inj c hc x hx
    have h : A.mulVecLin (fun x : S => c x) = 0 := by
      funext ⟨i,k⟩
      exact (coord c i k).trans (hc i k)
    exact congrFun (inj _ h) ⟨x,hx⟩
  · intro test v hv
    let c : ℤ → ℝ := fun x => if h : x ∈ S then v ⟨x,h⟩ else 0
    have he : (fun x : S => c x) = v := by funext x; simp [c,x.property]
    have h : ∀ i : Fin n, ∀ k : Fin d, (∑ x ∈ S ∩ B i, c x * (x:ℝ)^k.val) = 0 := by
      intro i k
      rw [← coord c i k,he,hv]
      rfl
    rw [← he]
    funext x
    exact test c h x x.property
