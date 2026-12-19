import Mathlib

theorem Conjectures.Goldbach.Hpz68mConditional : (by
  classical
  exact
    ∀ (n : ℕ) (q f : Fin n → ℚ) (S : Finset (Fin n)) (z : Fin n → Bool) (c : ℚ),
      (∀ i, 0 < q i ∧ q i < 1 ∧ 0 < f i) →
      let W := fun x : Fin n → Bool => ∏ i, if x i then q i else 1-q i
      let Y := fun x : Fin n → Bool => ∏ i, if x i then f i else 1
      let A := fun i => 1-q i+q i*f i
      let B := fun i => 1-q i+q i*(f i)^2
      let C := Finset.univ.filter (fun x : Fin n → Bool => ∀ i ∈ S, x i = z i)
      let μ := (∏ i ∈ S, if z i then f i else 1) * ∏ i ∈ Sᶜ, A i
      (∑ x ∈ C, W x * (Y x-c)^2) =
        (1-(∏ i ∈ Sᶜ, (A i)^2/B i)) * (∑ x ∈ C, W x * (Y x)^2) +
        (∑ x ∈ C, W x) * (c-μ)^2) := by
  classical
  intro n q f S z c h
  dsimp only
  let w := fun (i : Fin n) (b : Bool) => if b then q i else 1 - q i
  let y := fun (i : Fin n) (b : Bool) => if b then f i else (1 : ℚ)
  let P := ∏ i ∈ S, w i (z i)
  let D := ∏ i ∈ S, y i (z i)
  have hm (k : ℕ) :
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ∀ i ∈ S, x i = z i),
        (∏ i, w i (x i)) * (∏ i, y i (x i)) ^ k) =
      P * D ^ k * ∏ i ∈ Sᶜ, (1 - q i + q i * f i ^ k) := by
    let g := fun (i : Fin n) (b : Bool) =>
      if i ∈ S then
        if b = z i then w i b * y i b ^ k else 0
      else w i b * y i b ^ k
    calc
      _ = ∑ x : Fin n → Bool, ∏ i, g i (x i) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : ∀ i ∈ S, x i = z i
        · rw [ite_eq_left hx, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro i _
          by_cases hi : i ∈ S
          · simp [g, hi, hx i hi]
          · simp [g, hi]
        · rw [ite_eq_right hx]
          push Not at hx
          obtain ⟨i, hi, hne⟩ := hx
          exact (Finset.prod_eq_zero (Finset.mem_univ i)
            (by simp [g, hi, hne])).symm
      _ = ∏ i, ∑ b : Bool, g i b := by
        exact (Fintype.prod_sum g).symm
      _ = _ := by
        rw [← Finset.prod_mul_prod_compl S]
        congr 1
        · dsimp only [P, D]
          rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro i hi
          cases hz : z i <;> simp [g, hi, hz]
        · apply Finset.prod_congr rfl
          intro i hi
          have hi' : i ∉ S := Finset.mem_compl.mp hi
          simp [g, hi', w, y] <;> ring
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  simp only [pow_zero, mul_one, sub_add_cancel, Finset.prod_const_one] at h0
  simp only [pow_one] at h1
  have hb : 0 < ∏ i ∈ Sᶜ, (1 - q i + q i * f i ^ 2) := by
    apply Finset.prod_pos
    intro i _
    exact add_pos (sub_pos.mpr (h i).2.1)
      (mul_pos (h i).1 (pow_pos (h i).2.2 2))
  have hb' := ne_of_gt hb
  let C := Finset.univ.filter (fun x : Fin n → Bool => ∀ i ∈ S, x i = z i)
  let W := fun x : Fin n → Bool => ∏ i, w i (x i)
  let Y := fun x : Fin n → Bool => ∏ i, y i (x i)
  have he :
      (∑ x ∈ C, W x * (Y x - c) ^ 2) =
      (∑ x ∈ C, W x * Y x ^ 2) -
        2 * c * (∑ x ∈ C, W x * Y x) +
        c ^ 2 * (∑ x ∈ C, W x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  change (∑ x ∈ C, W x * (Y x - c) ^ 2) =
    (1 - (∏ i ∈ Sᶜ, (1 - q i + q i * f i) ^ 2 /
      (1 - q i + q i * f i ^ 2))) * (∑ x ∈ C, W x * Y x ^ 2) +
    (∑ x ∈ C, W x) * (c - D * ∏ i ∈ Sᶜ, (1 - q i + q i * f i)) ^ 2
  rw [he]
  change (∑ x ∈ C, W x) = P at h0
  change (∑ x ∈ C, W x * Y x) =
    P * D * ∏ i ∈ Sᶜ, (1 - q i + q i * f i) at h1
  change (∑ x ∈ C, W x * Y x ^ 2) =
    P * D ^ 2 * ∏ i ∈ Sᶜ, (1 - q i + q i * f i ^ 2) at h2
  rw [h0, h1, h2, Finset.prod_div_distrib, Finset.prod_pow]
  field_simp
  <;> ring
