import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma exists_orth_proj (X S : Finset ℕ) (v : ℕ → ℕ → ℝ) :
    ∀ y : ℕ → ℝ, ∃ a : ℕ → ℝ,
      ∀ i ∈ S, (∑ x ∈ X, (y x - ∑ j ∈ S, a j * v j x) * v i x) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro y
    exact ⟨fun _ => 0, by simp⟩
  | @insert k S hk ih =>
    intro y
    obtain ⟨a₀, ha₀⟩ := ih y
    obtain ⟨b₀, hb₀⟩ := ih (v k)
    let y₀ : ℕ → ℝ := fun x => y x - ∑ j ∈ S, a₀ j * v j x
    let u : ℕ → ℝ := fun x => v k x - ∑ j ∈ S, b₀ j * v j x
    let denom : ℝ := ∑ x ∈ X, (u x) ^ 2
    let t : ℝ := if denom = 0 then 0 else (∑ x ∈ X, y₀ x * u x) / denom
    let a : ℕ → ℝ := fun j => if j = k then t else a₀ j - t * b₀ j
    refine ⟨a, ?_⟩
    have hres : ∀ x : ℕ, y x - ∑ j ∈ insert k S, a j * v j x = y₀ x - t * u x := by
      intro x
      rw [Finset.sum_insert hk]
      have hsum : ∑ j ∈ S, a j * v j x =
          (∑ j ∈ S, a₀ j * v j x) - t * (∑ j ∈ S, b₀ j * v j x) := by
        have h1 : ∑ j ∈ S, a j * v j x = ∑ j ∈ S, (a₀ j * v j x - t * (b₀ j * v j x)) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hjk : j ≠ k := fun h => hk (h ▸ hj)
          simp only [a, hjk, ↓reduceIte]
          ring
        rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [a, ↓reduceIte, y₀, u]
      rw [hsum]
      ring
    have horthS : ∀ i ∈ S, (∑ x ∈ X, (y₀ x - t * u x) * v i x) = 0 := by
      intro i hi
      have hsub : ∑ x ∈ X, (y₀ x - t * u x) * v i x =
          (∑ x ∈ X, y₀ x * v i x) - t * (∑ x ∈ X, u x * v i x) := by
        have h1 : ∑ x ∈ X, (y₀ x - t * u x) * v i x =
            ∑ x ∈ X, (y₀ x * v i x - t * (u x * v i x)) := by
          apply Finset.sum_congr rfl
          intro x _
          ring
        rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsub, ha₀ i hi, hb₀ i hi]
      ring
    have horthU : (∑ x ∈ X, (y₀ x - t * u x) * u x) = 0 := by
      have hsub : ∑ x ∈ X, (y₀ x - t * u x) * u x =
          (∑ x ∈ X, y₀ x * u x) - t * denom := by
        have h1 : ∑ x ∈ X, (y₀ x - t * u x) * u x =
            ∑ x ∈ X, (y₀ x * u x - t * (u x) ^ 2) := by
          apply Finset.sum_congr rfl
          intro x _
          ring
        rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsub]
      by_cases hd : denom = 0
      · have hu0 : ∀ x ∈ X, u x = 0 := by
          intro x hx
          have hsq : (u x) ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => sq_nonneg (u z))).mp hd x hx
          exact sq_eq_zero_iff.mp hsq
        have hyu : ∑ x ∈ X, y₀ x * u x = 0 :=
          Finset.sum_eq_zero (fun x hx => by simp [hu0 x hx])
        simp [t, hd, hyu]
      · simp only [t, hd, ↓reduceIte]
        field_simp
        ring
    intro i hi
    have hrew : ∑ x ∈ X, (y x - ∑ j ∈ insert k S, a j * v j x) * v i x =
        ∑ x ∈ X, (y₀ x - t * u x) * v i x :=
      Finset.sum_congr rfl (fun x _ => by rw [hres x])
    rw [hrew]
    rcases Finset.mem_insert.mp hi with hik | hiS
    · rw [hik]
      have hvk : ∀ x : ℕ, v k x = u x + ∑ j ∈ S, b₀ j * v j x := fun x => by
        simp only [u]; ring
      calc ∑ x ∈ X, (y₀ x - t * u x) * v k x
          = ∑ x ∈ X, ((y₀ x - t * u x) * u x + ∑ j ∈ S, b₀ j * ((y₀ x - t * u x) * v j x)) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [hvk x, mul_add, Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro j _
            ring
        _ = (∑ x ∈ X, (y₀ x - t * u x) * u x) +
              ∑ j ∈ S, b₀ j * (∑ x ∈ X, (y₀ x - t * u x) * v j x) := by
            rw [Finset.sum_add_distrib, Finset.sum_comm]
            congr 1
            apply Finset.sum_congr rfl
            intro j _
            rw [← Finset.mul_sum]
        _ = 0 + ∑ j ∈ S, b₀ j * 0 := by
            rw [horthU]
            congr 1
            apply Finset.sum_congr rfl
            intro j hj
            rw [horthS j hj]
        _ = 0 := by simp
    · exact horthS i hiS

theorem Conjectures.Goldbach.Hpi18vProjection : (by
  classical
  exact
    ∀ (X I : Finset ℕ) (v : ℕ → ℕ → ℝ),
    let R := fun (S : Finset ℕ) (a : ℕ → ℝ) (x : ℕ) => 1 - ∑ i ∈ S, a i * v i x
    let E := fun (S : Finset ℕ) (a : ℕ → ℝ) => ∑ x ∈ X, (R S a x)^2

    let Z := X.filter (fun x => ∀ i ∈ I, v i x = 0)
    ∃ a : ℕ → ℝ, (∀ i ∈ I, (∑ x ∈ X, R I a x * v i x) = 0) ∧
      (∀ b : ℕ → ℝ, E I a ≤ E I b) ∧
      E I a = (X.card : ℝ) - ∑ i ∈ I, a i * (∑ x ∈ X, v i x) ∧
      (Z.card : ℝ) ≤ E I a ∧
      (E I a = (Z.card : ℝ) ↔ ∀ x ∈ X \ Z, R I a x = 0)) := by
  classical
  dsimp only
  intro X I v
  let R := fun (S : Finset ℕ) (a : ℕ → ℝ) (x : ℕ) => 1 - ∑ i ∈ S, a i * v i x
  let E := fun (S : Finset ℕ) (a : ℕ → ℝ) => ∑ x ∈ X, (R S a x) ^ 2
  let Z := X.filter (fun x => ∀ i ∈ I, v i x = 0)
  obtain ⟨a, ha⟩ := exists_orth_proj X I v (fun _ => 1)
  have horth : ∀ i ∈ I, (∑ x ∈ X, R I a x * v i x) = 0 := ha
  have hlin : ∀ c : ℕ → ℝ, (∑ x ∈ X, R I a x * (∑ i ∈ I, c i * v i x)) = 0 := by
    intro c
    calc ∑ x ∈ X, R I a x * (∑ i ∈ I, c i * v i x)
        = ∑ x ∈ X, ∑ i ∈ I, c i * (R I a x * v i x) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = ∑ i ∈ I, c i * (∑ x ∈ X, R I a x * v i x) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.mul_sum]
      _ = 0 := Finset.sum_eq_zero (fun i hi => by rw [horth i hi, mul_zero])
  have hmin : ∀ b : ℕ → ℝ, E I a ≤ E I b := by
    intro b
    let d : ℕ → ℝ := fun x => ∑ i ∈ I, (a i - b i) * v i x
    have hRb : ∀ x : ℕ, R I b x = R I a x + d x := by
      intro x
      simp only [R, d]
      have hsub : ∑ i ∈ I, (a i - b i) * v i x =
          (∑ i ∈ I, a i * v i x) - ∑ i ∈ I, b i * v i x := by
        have h1 : ∑ i ∈ I, (a i - b i) * v i x =
            ∑ i ∈ I, (a i * v i x - b i * v i x) :=
          Finset.sum_congr rfl (fun i _ => by ring)
        rw [h1, Finset.sum_sub_distrib]
      rw [hsub]
      ring
    have hexp : E I b = E I a + 2 * (∑ x ∈ X, R I a x * d x) + ∑ x ∈ X, (d x) ^ 2 := by
      simp only [E]
      calc ∑ x ∈ X, (R I b x) ^ 2
          = ∑ x ∈ X, ((R I a x) ^ 2 + 2 * (R I a x * d x) + (d x) ^ 2) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [hRb x]
            ring
        _ = (∑ x ∈ X, (R I a x) ^ 2) + 2 * (∑ x ∈ X, R I a x * d x) + ∑ x ∈ X, (d x) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcross : ∑ x ∈ X, R I a x * d x = 0 := hlin (fun i => a i - b i)
    have hsq : 0 ≤ ∑ x ∈ X, (d x) ^ 2 := Finset.sum_nonneg (fun x _ => sq_nonneg (d x))
    linarith
  have hformula : E I a = (X.card : ℝ) - ∑ i ∈ I, a i * (∑ x ∈ X, v i x) := by
    have h1 : E I a = ∑ x ∈ X, R I a x * 1 - ∑ x ∈ X, R I a x * (∑ i ∈ I, a i * v i x) := by
      simp only [E]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      simp only [R]
      ring
    rw [h1, hlin a, sub_zero]
    have h2 : ∑ x ∈ X, R I a x * 1 =
        (∑ _x ∈ X, (1 : ℝ)) - ∑ x ∈ X, ∑ i ∈ I, a i * v i x := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      simp only [R]
      ring
    rw [h2, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum]
  have hsplit : E I a = (Z.card : ℝ) + ∑ x ∈ X \ Z, (R I a x) ^ 2 := by
    have hZsub : Z ⊆ X := Finset.filter_subset _ _
    have hpart : E I a = (∑ x ∈ Z, (R I a x) ^ 2) + ∑ x ∈ X \ Z, (R I a x) ^ 2 := by
      simp only [E]
      rw [← Finset.sum_sdiff hZsub, add_comm]
    have hZval : ∑ x ∈ Z, (R I a x) ^ 2 = (Z.card : ℝ) := by
      have h1 : ∑ x ∈ Z, (R I a x) ^ 2 = ∑ _x ∈ Z, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hv0 : ∀ i ∈ I, v i x = 0 := (Finset.mem_filter.mp hx).2
        have hsum0 : ∑ i ∈ I, a i * v i x = 0 :=
          Finset.sum_eq_zero (fun i hi => by rw [hv0 i hi, mul_zero])
        simp [R, hsum0]
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hpart, hZval]
  have hge : (Z.card : ℝ) ≤ E I a := by
    rw [hsplit]
    have : 0 ≤ ∑ x ∈ X \ Z, (R I a x) ^ 2 := Finset.sum_nonneg (fun x _ => sq_nonneg _)
    linarith
  have heq_iff : E I a = (Z.card : ℝ) ↔ ∀ x ∈ X \ Z, R I a x = 0 := by
    rw [hsplit]
    constructor
    · intro h x hx
      have hsum0 : ∑ y ∈ X \ Z, (R I a y) ^ 2 = 0 := by linarith
      have hsq : (R I a x) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (R I a y))).mp hsum0 x hx
      exact sq_eq_zero_iff.mp hsq
    · intro h
      have hsum0 : ∑ y ∈ X \ Z, (R I a y) ^ 2 = 0 :=
        Finset.sum_eq_zero (fun y hy => by rw [h y hy]; ring)
      linarith
  exact ⟨a, horth, hmin, hformula, hge, heq_iff⟩
