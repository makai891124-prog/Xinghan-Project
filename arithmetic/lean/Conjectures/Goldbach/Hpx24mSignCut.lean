import Mathlib

theorem Conjectures.Goldbach.Hpx24mSignCut : (by
  classical
  exact
    ∀ (n : ℕ) (H : Fin n → Fin n → ℚ),
      (∀ i j, H i j = H j i) →
      let q := fun (x : Fin n → ℚ) => ∑ i, ∑ j, x i * H i j * x j
      let h := fun (s : Fin n → Bool) (i j : Fin n) => if s i = s j then H i j else -H i j
      let conn := fun (s : Fin n → Bool) =>
        ∀ U : Finset (Fin n), U.Nonempty → U ≠ Finset.univ →
        ∃ i ∈ U, ∃ j ∉ U, h s i j < 0
      (∀ i, ∀ x : Fin n → ℚ, x i = 0 → 0 ≤ q x) →
      ∀ x : Fin n → ℚ, q x < 0 →
      let s := fun i => decide (x i < 0)
      conn s ∧ ∀ U : Finset (Fin n), U.Nonempty → U ≠ Finset.univ →
        (∑ i ∈ U, ∑ j ∈ Uᶜ, |x i| * h s i j * |x j|) < 0) := by
  classical
  intro n H hHsym
  let q : (Fin n → ℚ) → ℚ := fun x => ∑ i, ∑ j, x i * H i j * x j
  let h : (Fin n → Bool) → Fin n → Fin n → ℚ :=
    fun s i j => if s i = s j then H i j else -H i j
  let conn : (Fin n → Bool) → Prop := fun s =>
    ∀ U : Finset (Fin n), U.Nonempty → U ≠ Finset.univ →
      ∃ i ∈ U, ∃ j ∉ U, h s i j < 0
  change (∀ i, ∀ x : Fin n → ℚ, x i = 0 → 0 ≤ q x) →
    ∀ x : Fin n → ℚ, q x < 0 →
      let s := fun i => decide (x i < 0)
      conn s ∧ ∀ U : Finset (Fin n), U.Nonempty → U ≠ Finset.univ →
        (∑ i ∈ U, ∑ j ∈ Uᶜ, |x i| * h s i j * |x j|) < 0
  intro hdel x hqxneg
  let s : Fin n → Bool := fun i => decide (x i < 0)
  change conn s ∧ ∀ U : Finset (Fin n), U.Nonempty → U ≠ Finset.univ →
    (∑ i ∈ U, ∑ j ∈ Uᶜ, |x i| * h s i j * |x j|) < 0
  let y : Fin n → ℚ := fun i => |x i|
  have hpoint : ∀ i j : Fin n,
      x i * H i j * x j = y i * h s i j * y j := by
    intro i j
    dsimp only [y, h, s]
    by_cases hxi : x i < 0 <;> by_cases hxj : x j < 0
    · simp [hxi, hxj, abs_of_neg hxi, abs_of_neg hxj]
    · simp [hxi, hxj, abs_of_neg hxi, abs_of_nonneg (le_of_not_gt hxj)]
    · simp [hxi, hxj, abs_of_nonneg (le_of_not_gt hxi), abs_of_neg hxj]
    · simp [hxi, hxj, abs_of_nonneg (le_of_not_gt hxi), abs_of_nonneg (le_of_not_gt hxj)]
  have hsym_h : ∀ (s' : Fin n → Bool) (i j : Fin n), h s' i j = h s' j i := by
    intro s' i j
    dsimp only [h]
    by_cases heq : s' i = s' j
    · have heq' : s' j = s' i := heq.symm
      rw [if_pos heq, if_pos heq', hHsym i j]
    · have heq' : s' j ≠ s' i := fun hji => heq hji.symm
      rw [if_neg heq, if_neg heq', hHsym i j]
  let B : (Fin n → ℚ) → (Fin n → ℚ) → ℚ :=
    fun a b => ∑ i, ∑ j, a i * h s i j * b j
  let qS : (Fin n → ℚ) → ℚ := fun a => B a a
  have hBsym : ∀ a b : Fin n → ℚ, B a b = B b a := by
    intro a b
    dsimp only [B]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsym_h s j i]
    ring
  have hB_add_left : ∀ a b c : Fin n → ℚ, B (a + b) c = B a c + B b c := by
    intro a b c
    dsimp only [B]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Pi.add_apply]
    ring
  have hB_add_right : ∀ a b c : Fin n → ℚ, B a (b + c) = B a b + B a c := by
    intro a b c
    dsimp only [B]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Pi.add_apply]
    ring
  have hqx : q x = qS y := by
    dsimp only [q, qS, B]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact hpoint i j
  have hpoint_filter : ∀ (A : Finset (Fin n)) (i j : Fin n),
      (if i ∈ A then x i else 0) * H i j * (if j ∈ A then x j else 0) =
        (if i ∈ A then y i else 0) * h s i j * (if j ∈ A then y j else 0) := by
    intro A i j
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · simpa [hi, hj] using hpoint i j
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  have hcross_neg : ∀ U : Finset (Fin n), U.Nonempty → U ≠ Finset.univ →
      (∑ i ∈ U, ∑ j ∈ Uᶜ, y i * h s i j * y j) < 0 := by
    intro U hUne hUniv
    let Uc : Finset (Fin n) := Uᶜ
    let yU : Fin n → ℚ := fun i => if i ∈ U then y i else 0
    let yV : Fin n → ℚ := fun i => if i ∈ Uc then y i else 0
    let xU : Fin n → ℚ := fun i => if i ∈ U then x i else 0
    let xV : Fin n → ℚ := fun i => if i ∈ Uc then x i else 0
    let Cross : ℚ := ∑ i ∈ U, ∑ j ∈ Uc, y i * h s i j * y j
    have hUc_mem : ∀ j : Fin n, j ∈ Uc ↔ j ∉ U := by
      intro j
      dsimp only [Uc]
      simp
    have hy_sum : y = yU + yV := by
      funext i
      dsimp only [yU, yV]
      by_cases hi : i ∈ U
      · have hi' : i ∉ Uc := by
          intro hmem
          exact (hUc_mem i).mp hmem hi
        simp [hi, hi']
      · have hi' : i ∈ Uc := (hUc_mem i).mpr hi
        simp [hi, hi']
    have hxU_zero_exists : ∃ j0, j0 ∉ U := by
      by_contra h
      apply hUniv
      apply Finset.eq_univ_of_forall
      intro j
      by_contra hj
      exact h ⟨j, hj⟩
    obtain ⟨j0, hj0⟩ := hxU_zero_exists
    have hxU_zero : xU j0 = 0 := by
      dsimp only [xU]
      simp [hj0]
    have hqxU_nonneg : 0 ≤ q xU := hdel j0 xU hxU_zero
    have hqS_yU_eq : qS yU = q xU := by
      dsimp only [qS, B, q, yU, xU]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact (hpoint_filter U i j).symm
    have hqS_yU_nonneg : 0 ≤ qS yU := by
      rw [hqS_yU_eq]
      exact hqxU_nonneg
    obtain ⟨i0, hi0⟩ := hUne
    have hxV_zero : xV i0 = 0 := by
      dsimp only [xV]
      have hi0' : i0 ∉ Uc := by
        intro hmem
        exact (hUc_mem i0).mp hmem hi0
      simp [hi0']
    have hqxV_nonneg : 0 ≤ q xV := hdel i0 xV hxV_zero
    have hqS_yV_eq : qS yV = q xV := by
      dsimp only [qS, B, q, yV, xV]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      have hp := hpoint_filter Uc i j
      simpa only [Uc] using hp.symm
    have hqS_yV_nonneg : 0 ≤ qS yV := by
      rw [hqS_yV_eq]
      exact hqxV_nonneg
    have hCross_BUV : B yU yV = Cross := by
      dsimp only [B, Cross, yU, yV]
      calc
        (∑ i, ∑ j, (if i ∈ U then y i else 0) * h s i j *
            (if j ∈ Uc then y j else 0))
            = ∑ i, ∑ j, (if i ∈ U then
                (if j ∈ Uc then y i * h s i j * y j else 0) else 0) := by
                apply Finset.sum_congr rfl
                intro i hi
                apply Finset.sum_congr rfl
                intro j hj
                by_cases hiu : i ∈ U <;> by_cases hju : j ∈ Uc <;> simp [hiu, hju]
        _ = ∑ i, (if i ∈ U then
              ∑ j, (if j ∈ Uc then y i * h s i j * y j else 0) else 0) := by
                apply Finset.sum_congr rfl
                intro i hi
                by_cases hiu : i ∈ U
                · simp [hiu]
                · simp [hiu]
        _ = ∑ i ∈ U, ∑ j, (if j ∈ Uc then y i * h s i j * y j else 0) := by
                rw [Finset.sum_ite_mem]
                simp
        _ = ∑ i ∈ U, ∑ j ∈ Uc, y i * h s i j * y j := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [Finset.sum_ite_mem]
                simp
    have hq_add : qS y = qS yU + qS yV + B yU yV + B yV yU := by
      rw [hy_sum]
      dsimp only [qS]
      calc
        B (yU + yV) (yU + yV)
            = B yU (yU + yV) + B yV (yU + yV) := hB_add_left yU yV (yU + yV)
        _ = (B yU yU + B yU yV) + (B yV yU + B yV yV) := by
                rw [hB_add_right, hB_add_right]
        _ = B yU yU + B yV yV + B yU yV + B yV yU := by ring
    have hdecomp : qS y = qS yU + qS yV + 2 * Cross := by
      calc
        qS y = qS yU + qS yV + B yU yV + B yV yU := hq_add
        _ = qS yU + qS yV + Cross + Cross := by
                rw [hCross_BUV, hBsym yV yU, hCross_BUV]
        _ = qS yU + qS yV + 2 * Cross := by ring
    have hqSy_neg : qS y < 0 := by
      rw [← hqx]
      exact hqxneg
    have hCross_neg : Cross < 0 := by linarith
    simpa only [Cross, Uc] using hCross_neg
  constructor
  · intro U hUne hUniv
    have hcross := hcross_neg U hUne hUniv
    by_contra hno
    have hnonneg : ∀ i ∈ U, ∀ j ∈ Uᶜ,
        0 ≤ y i * h s i j * y j := by
      intro i hi j hj
      have hjU : j ∉ U := by simpa using hj
      have hh : 0 ≤ h s i j := by
        by_contra hhlt
        rw [not_le] at hhlt
        exact hno ⟨i, hi, j, hjU, hhlt⟩
      exact mul_nonneg (mul_nonneg (abs_nonneg (x i)) hh) (abs_nonneg (x j))
    have hsum_nonneg : 0 ≤ ∑ i ∈ U, ∑ j ∈ Uᶜ, y i * h s i j * y j :=
      Finset.sum_nonneg fun i hi =>
        Finset.sum_nonneg fun j hj => hnonneg i hi j hj
    linarith
  · intro U hUne hUniv
    simpa only [y] using hcross_neg U hUne hUniv

