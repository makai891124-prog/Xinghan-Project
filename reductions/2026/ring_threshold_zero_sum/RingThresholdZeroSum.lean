import Mathlib

/-!
# Ring Edit-Cost Threshold Dichotomy, Conflict-Free Zero-Sum Box & Zariski Pullback

Standalone pure-`Mathlib` formalization in Lean 4 (compatible with Lean 4.28–4.36) for
the **Xinghan Project (星汉计划)** `reductions/2026/ring_threshold_zero_sum` module.

## Main Theorems

1. `edited_ring_cost_threshold`: Exact sharp threshold dichotomy `k ≤ b * r + 2` between
   linear ring-edit cost `P = 1 + (k - 1) / b` and geometric window-tail cost
   `W = min (r + 1) k + ∑_{j < k - min (r + 1) k} (1 / b)^{j + 1}` for all `b ≥ 2, k ≥ 3`.
2. `edited_ring_cost_ne`: Strict non-degeneracy (`P ≠ W`) across the entire integer parameter
   domain `b ≥ 2, k ≥ 3, r ≥ 0`.
3. `conflict_free_zero_sum_box`: Hypergraph / directed-edge downward-closed conflict
   exclusion forces `∑ l_i ≤ 0 ≤ ∑ u_i` and guarantees an exact zero-sum vector `z ∈ [l, u]`.
4. `mvPolynomial_eval_comp` & `mvPolynomial_zariski_pullback`: General affine polynomial
   morphism pullback preserving `MvPolynomial` vanishing-ideal (Zariski) closures over any
   commutative ring.
-/

namespace Xinghan.RingThresholdZeroSum

section EditedRingThreshold

/-- Sharp integer threshold `k ≤ b * r + 2` separating the linear ring-edit cost
`1 + (k - 1) / b` from the truncated geometric tail cost
`min (r + 1) k + ∑_{j < k - min (r + 1) k} (1 / b)^{j + 1}` for all `b ≥ 2` and `k ≥ 3`. -/
theorem edited_ring_cost_threshold (b k r : ℕ) (hb : 2 ≤ b) (hk : 3 ≤ k) :
    let a : ℝ := 1 / (b : ℝ)
    let m := min (r + 1) k
    let P := 1 + ((k : ℝ) - 1) * a
    let W := (m : ℝ) + ∑ j ∈ Finset.range (k - m), a ^ (j + 1)
    (P < W ↔ k ≤ b * r + 2) ∧ (W < P ↔ b * r + 2 < k) := by
  classical
  dsimp only
  set a : ℝ := 1 / (b : ℝ)
  set m : ℕ := min (r + 1) k
  set P : ℝ := 1 + ((k : ℝ) - 1) * a
  set W : ℝ := (m : ℝ) + ∑ j ∈ Finset.range (k - m), a ^ (j + 1)
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have ha_pos : 0 < a := div_pos zero_lt_one hb_pos
  have ha_le_half : a ≤ 1 / 2 := by
    dsimp [a]
    rw [div_le_div_iff₀ hb_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hba : (b : ℝ) * a = 1 := mul_one_div_cancel hb_pos.ne'
  have hsum_nonneg : ∀ N : ℕ, 0 ≤ ∑ j ∈ Finset.range N, a ^ (j + 1) := fun N =>
    Finset.sum_nonneg (fun _ _ => pow_nonneg ha_pos.le _)
  have hsum_bound : ∀ N : ℕ, (∑ j ∈ Finset.range N, a ^ (j + 1)) ≤ 2 * a - 2 * a ^ (N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hpow : 0 ≤ a ^ (n + 1) := pow_nonneg ha_pos.le _
      have hstep : 2 * a ^ (n + 2) ≤ a ^ (n + 1) := by
        rw [pow_succ]
        nlinarith
      linarith
  have hsum_lt : ∀ N : ℕ, (∑ j ∈ Finset.range N, a ^ (j + 1)) < 2 * a := by
    intro N
    have h1 := hsum_bound N
    have h2 : 0 < a ^ (N + 1) := pow_pos ha_pos _
    linarith
  have h_gt : b * r + 2 < k → W < P := by
    intro hgt
    have hrk : r + 1 ≤ k := by nlinarith
    have hm_eq : m = r + 1 := Nat.min_eq_left hrk
    have hm_cast : (m : ℝ) = (r : ℝ) + 1 := by
      rw [hm_eq]
      push_cast
      ring
    have hk_ge : b * r + 3 ≤ k := by omega
    have hk_cast : (b : ℝ) * (r : ℝ) + 3 ≤ (k : ℝ) := by exact_mod_cast hk_ge
    have hP_ge : (m : ℝ) + 2 * a ≤ P := by
      dsimp [P]
      have hmul : ((b : ℝ) * (r : ℝ) + 2) * a ≤ ((k : ℝ) - 1) * a :=
        mul_le_mul_of_nonneg_right (by linarith) ha_pos.le
      have hexp : 1 + ((b : ℝ) * (r : ℝ) + 2) * a = (r : ℝ) + 1 + 2 * a := by
        calc 1 + ((b : ℝ) * (r : ℝ) + 2) * a
            = 1 + ((b : ℝ) * a) * (r : ℝ) + 2 * a := by ring
          _ = (r : ℝ) + 1 + 2 * a := by rw [hba]; ring
      linarith
    have hW_lt : W < (m : ℝ) + 2 * a := by
      dsimp [W]
      linarith [hsum_lt (k - m)]
    linarith
  have h_lt : k ≤ b * r + 2 → P < W := by
    intro hle
    by_cases hkm : k ≤ r + 1
    · have hm_eq : m = k := Nat.min_eq_right hkm
      have hm_cast : (m : ℝ) = (k : ℝ) := by rw [hm_eq]
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hP_lt : P < (k : ℝ) := by
        dsimp [P]
        have : ((k : ℝ) - 1) * a ≤ ((k : ℝ) - 1) * (1 / 2) :=
          mul_le_mul_of_nonneg_left ha_le_half (by linarith)
        linarith
      have hW_ge : (k : ℝ) ≤ W := by
        dsimp [W]
        linarith [hsum_nonneg (k - m)]
      linarith
    · have hr1 : 1 ≤ r := by nlinarith
      have hrk : r + 1 ≤ k := by omega
      have hm_eq : m = r + 1 := Nat.min_eq_left hrk
      have hm_cast : (m : ℝ) = (r : ℝ) + 1 := by
        rw [hm_eq]
        push_cast
        ring
      by_cases htop : k = b * r + 2
      · have h2 : 2 ≤ k - m := by
          rw [hm_eq, htop]
          have : r + 3 ≤ b * r + 2 := by nlinarith
          omega
        have hsub : (∑ j ∈ Finset.range 2, a ^ (j + 1)) ≤ ∑ j ∈ Finset.range (k - m), a ^ (j + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h2)
            (fun _ _ _ => pow_nonneg ha_pos.le _)
        have htwo : (∑ j ∈ Finset.range 2, a ^ (j + 1)) = a + a ^ 2 := by
          simp [Finset.sum_range_succ]
        have hk_cast : (k : ℝ) = (b : ℝ) * (r : ℝ) + 2 := by
          rw [htop]
          push_cast
          ring
        have hP_eq : P = (m : ℝ) + a := by
          dsimp [P]
          rw [hk_cast, hm_cast]
          calc 1 + ((b : ℝ) * (r : ℝ) + 2 - 1) * a
              = 1 + ((b : ℝ) * a) * (r : ℝ) + a := by ring
            _ = (r : ℝ) + 1 + a := by rw [hba]; ring
        have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha_pos
        dsimp [W]
        linarith
      · have hle1 : k ≤ b * r + 1 := by omega
        have h1 : 1 ≤ k - m := by
          rw [hm_eq]
          omega
        have hsub : (∑ j ∈ Finset.range 1, a ^ (j + 1)) ≤ ∑ j ∈ Finset.range (k - m), a ^ (j + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h1)
            (fun _ _ _ => pow_nonneg ha_pos.le _)
        have hone : (∑ j ∈ Finset.range 1, a ^ (j + 1)) = a := by simp
        have hk_cast : (k : ℝ) ≤ (b : ℝ) * (r : ℝ) + 1 := by exact_mod_cast hle1
        have hP_le : P ≤ (m : ℝ) := by
          dsimp [P]
          rw [hm_cast]
          have hmul : ((k : ℝ) - 1) * a ≤ ((b : ℝ) * (r : ℝ)) * a :=
            mul_le_mul_of_nonneg_right (by linarith) ha_pos.le
          have hexp : 1 + ((b : ℝ) * (r : ℝ)) * a = (r : ℝ) + 1 := by
            calc 1 + ((b : ℝ) * (r : ℝ)) * a
                = 1 + ((b : ℝ) * a) * (r : ℝ) := by ring
              _ = (r : ℝ) + 1 := by rw [hba]; ring
          linarith
        dsimp [W]
        linarith
  refine ⟨⟨?_, h_lt⟩, ⟨?_, h_gt⟩⟩
  · intro hPW
    by_contra hnk
    exact lt_asymm hPW (h_gt (by omega))
  · intro hWP
    by_contra hnk
    exact lt_asymm hWP (h_lt (by omega))

/-- No integer parameter triple `(b, k, r)` with `b ≥ 2, k ≥ 3` ever produces equality `P = W`. -/
theorem edited_ring_cost_ne (b k r : ℕ) (hb : 2 ≤ b) (hk : 3 ≤ k) :
    let a : ℝ := 1 / (b : ℝ)
    let m := min (r + 1) k
    1 + ((k : ℝ) - 1) * a ≠ (m : ℝ) + ∑ j ∈ Finset.range (k - m), a ^ (j + 1) := by
  obtain ⟨h1, h2⟩ := edited_ring_cost_threshold b k r hb hk
  by_cases hle : k ≤ b * r + 2
  · exact (h1.mpr hle).ne
  · exact (h2.mpr (by omega)).ne'

end EditedRingThreshold

section ConflictFreeZeroSumBox

/-- Downward-closed edge-conflict exclusion on both sign polarities (`q false = l`, `q true = -u`)
implies `∑ l_i ≤ 0 ≤ ∑ u_i` and hence guarantees an exact zero-sum point in the box `[l, u]`. -/
theorem conflict_free_zero_sum_box
    (V E J : Type*) [Fintype V] (s t : E → V) (D : E → Finset J)
    (l u : V → ℝ) (X Y : Bool → E → J → ℝ) (H : Bool → E → ℝ)
    (C : Bool → (E → ℕ) → (E → ℕ) → Prop)
    (hlu : ∀ i, l i ≤ u i)
    (hXY : ∀ b e, ∀ j ∈ D e, X b e j + Y b e j = H b e)
    (hsum : ∀ b e,
      let q := if b then (fun i => -u i) else l
      (∑ i, q i) - q (s e) - q (t e) ≤ -H b e)
    (hdown : ∀ b a c a' c', C b a c → a' ≤ a → c' ≤ c → C b a' c')
    (hCAB : ∀ b,
      let q := if b then (fun i => -u i) else l
      C b (fun e => ((D e).filter fun j => X b e j < q (s e)).card)
          (fun e => ((D e).filter fun j => Y b e j < q (t e)).card))
    (hno : ∀ b a c, C b a c → ¬ (∀ e, a e + c e = (D e).card)) :
    ∃ z : V → ℝ, (∑ i, z i) = 0 ∧ ∀ i, l i ≤ z i ∧ z i ≤ u i := by
  classical
  let q : Bool → V → ℝ := fun b => if b then (fun i => -u i) else l
  let A : Bool → E → ℕ := fun b e => ((D e).filter fun j => X b e j < q b (s e)).card
  let B : Bool → E → ℕ := fun b e => ((D e).filter fun j => Y b e j < q b (t e)).card
  have hq_nonpos : ∀ b : Bool, (∑ i : V, q b i) ≤ 0 := by
    intro b
    by_contra hpos
    rw [not_le] at hpos
    let a' : E → ℕ := A b
    let c' : E → ℕ := fun e => ((D e).filter fun j => ¬ (X b e j < q b (s e))).card
    have hc' : c' ≤ B b := by
      intro e
      apply Finset.card_le_card
      intro j hj
      simp only [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      have h1 : q b (s e) ≤ X b e j := not_lt.mp hj.2
      have h2 := hXY b e j hj.1
      have h3 : (∑ i, q b i) - q b (s e) - q b (t e) ≤ -H b e := hsum b e
      linarith
    have hC' : C b a' c' := hdown b (A b) (B b) a' c' (hCAB b) le_rfl hc'
    have hpart : ∀ e : E, a' e + c' e = (D e).card := by
      intro e
      dsimp only [a', c', A]
      have hdisj : Disjoint ((D e).filter fun j => X b e j < q b (s e))
          ((D e).filter fun j => ¬ (X b e j < q b (s e))) :=
        Finset.disjoint_left.mpr fun _ h1 h2 =>
          (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : ((D e).filter fun j => X b e j < q b (s e)) ∪
          ((D e).filter fun j => ¬ (X b e j < q b (s e))) = D e := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact hno b a' c' hC' hpart
  have hl_sum : (∑ i : V, l i) ≤ 0 := hq_nonpos false
  have hu_neg : (∑ i : V, -u i) ≤ 0 := hq_nonpos true
  have hu_sum : 0 ≤ ∑ i : V, u i := by
    rw [Finset.sum_neg_distrib] at hu_neg
    linarith
  by_cases hEq : (∑ i : V, u i) = ∑ i : V, l i
  · refine ⟨l, by linarith, fun i => ⟨le_rfl, hlu i⟩⟩
  · have hle : (∑ i : V, l i) ≤ ∑ i : V, u i := Finset.sum_le_sum (fun i _ => hlu i)
    have hdiff : 0 < (∑ i : V, u i) - ∑ i : V, l i :=
      lt_of_le_of_ne (sub_nonneg.mpr hle) (Ne.symm (sub_ne_zero.mpr hEq))
    let α : ℝ := (- ∑ i : V, l i) / ((∑ i : V, u i) - ∑ i : V, l i)
    have hα0 : 0 ≤ α := div_nonneg (by linarith) hdiff.le
    have hα1 : α ≤ 1 := (div_le_one hdiff).mpr (by linarith)
    refine ⟨fun i => (1 - α) * l i + α * u i, ?_, fun i => ⟨?_, ?_⟩⟩
    · have hlin : (∑ i : V, ((1 - α) * l i + α * u i)) =
          (1 - α) * (∑ i : V, l i) + α * (∑ i : V, u i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hlin]
      have hα_mul : α * ((∑ i : V, u i) - ∑ i : V, l i) = - ∑ i : V, l i :=
        div_mul_cancel₀ _ hdiff.ne'
      linarith
    · have : 0 ≤ α * (u i - l i) := mul_nonneg hα0 (sub_nonneg.mpr (hlu i))
      linarith
    · have : 0 ≤ (1 - α) * (u i - l i) := mul_nonneg (sub_nonneg.mpr hα1) (sub_nonneg.mpr (hlu i))
      linarith

end ConflictFreeZeroSumBox

section ZariskiClosurePullback

/-- Composition law for `MvPolynomial.eval` along polynomial coordinate substitutions. -/
theorem mvPolynomial_eval_comp {R σ τ : Type*} [CommSemiring R]
    (a : σ → R) (F : τ → MvPolynomial σ R) (p : MvPolynomial τ R) :
    MvPolynomial.eval (fun t => MvPolynomial.eval a (F t)) p =
      MvPolynomial.eval a (MvPolynomial.eval₂Hom MvPolynomial.C F p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p t hp => simp [map_mul, hp]

/-- Any map `f : X → Y` represented in affine coordinates by multivariate polynomials
`F : τ → MvPolynomial σ R` maps the Zariski closure of `A ⊆ X` into the Zariski closure
of `B ⊆ Y` whenever `f(A) ⊆ B`. -/
theorem mvPolynomial_zariski_pullback {R σ τ X Y : Type*} [CommSemiring R]
    (coordsX : X → σ → R) (coordsY : Y → τ → R) (f : X → Y)
    (F : τ → MvPolynomial σ R)
    (hF : ∀ x : X, ∀ t : τ, coordsY (f x) t = MvPolynomial.eval (coordsX x) (F t))
    {A : Set X} {B : Set Y} (hAB : ∀ a ∈ A, f a ∈ B)
    {x : X}
    (hx : ∀ q : MvPolynomial σ R,
      (∀ a ∈ A, MvPolynomial.eval (coordsX a) q = 0) → MvPolynomial.eval (coordsX x) q = 0) :
    ∀ p : MvPolynomial τ R,
      (∀ b ∈ B, MvPolynomial.eval (coordsY b) p = 0) →
        MvPolynomial.eval (coordsY (f x)) p = 0 := by
  intro p hp
  have heq : ∀ z : X, MvPolynomial.eval (coordsY (f z)) p =
      MvPolynomial.eval (coordsX z) (MvPolynomial.eval₂Hom MvPolynomial.C F p) := by
    intro z
    have hfun : coordsY (f z) = fun t => MvPolynomial.eval (coordsX z) (F t) := funext (hF z)
    rw [hfun, mvPolynomial_eval_comp]
  rw [heq x]
  apply hx
  intro a ha
  rw [← heq a]
  exact hp (f a) (hAB a ha)

end ZariskiClosurePullback

section SolvableIdealNilpotency

/-- By Lie's theorem over `ℂ`, for any solvable Lie ideal `A` of a Lie algebra `L`,
every commutator `⁅z, a⁆` (`z ∈ L`, `a ∈ A`) acts nilpotently on every finite-dimensional
`L`-module `W`. -/
theorem lie_ideal_bracket_nilpotent
    {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (A : LieIdeal ℂ L) [LieAlgebra.IsSolvable A]
    (z : L) (a : A)
    (W : Type) [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    [LieRingModule L W] [LieModule ℂ L W] :
    IsNilpotent (LieModule.toEnd ℂ L W ⁅z, (a : L)⁆) := by
  suffices h : ∀ (k : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
      [LieRingModule L V] [LieModule ℂ L V],
      Module.finrank ℂ V ≤ k → IsNilpotent (LieModule.toEnd ℂ L V ⁅z, (a : L)⁆) from
    h (Module.finrank ℂ W) W le_rfl
  intro k
  induction k with
  | zero =>
    intro V _ _ _ _ _ hk
    have : Subsingleton V := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hk)
    exact ⟨1, Subsingleton.elim _ _⟩
  | succ k ih =>
    intro V _ _ _ _ _ hk
    cases subsingleton_or_nontrivial V with
    | inl _ => exact ⟨1, Subsingleton.elim _ _⟩
    | inr _ =>
      obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable ℂ A V
      let N : LieSubmodule ℂ L V := LieModule.weightSpaceOfIsLieTower ℂ V χ
      let Q := V ⧸ N
      let q : V →ₗ[ℂ] Q := N.toSubmodule.mkQ
      have hdim : Module.finrank ℂ Q ≤ k := by
        have : Nontrivial N.toSubmodule := hχ
        have _ : 0 < Module.finrank ℂ N.toSubmodule := Module.finrank_pos
        have _ := N.toSubmodule.finrank_quotient_add_finrank
        change Module.finrank ℂ (V ⧸ N.toSubmodule) ≤ k
        omega
      obtain ⟨r, hr⟩ := ih Q hdim
      have hpow : ∀ (t : ℕ) (w : V),
          q (((LieModule.toEnd ℂ L V ⁅z, (a : L)⁆) ^ t) w) =
            (((LieModule.toEnd ℂ L Q ⁅z, (a : L)⁆) ^ t) (q w)) := by
        intro t w
        induction t with
        | zero => simp
        | succ t iht =>
          rw [pow_succ', pow_succ' (LieModule.toEnd ℂ L Q _),
            mul_apply_eq_comp, mul_apply_eq_comp, ← iht]
          rfl
      have hkill : ∀ (y : V), y ∈ N → LieModule.toEnd ℂ L V ⁅z, (a : L)⁆ y = 0 := by
        intro y hy
        change ⁅⁅z, (a : L)⁆, y⁆ = 0
        have hy' : y ∈ LieModule.weightSpace V χ := hy
        have hzy : ⁅z, y⁆ ∈ LieModule.weightSpace V χ := N.lie_mem hy
        have hay : ⁅(a : L), y⁆ = χ a • y := (LieModule.mem_weightSpace χ y).mp hy' a
        have hazy : ⁅(a : L), ⁅z, y⁆⁆ = χ a • ⁅z, y⁆ :=
          (LieModule.mem_weightSpace χ ⁅z, y⁆).mp hzy a
        have hleib := leibniz_lie z (a : L) y
        rw [hay, lie_smul, hazy] at hleib
        calc ⁅⁅z, (a : L)⁆, y⁆
            = (⁅⁅z, (a : L)⁆, y⁆ + χ a • ⁅z, y⁆) - χ a • ⁅z, y⁆ := by abel
          _ = 0 := by rw [← hleib, sub_self]
      refine ⟨r + 1, LinearMap.ext fun w => ?_⟩
      rw [pow_succ', mul_apply_eq_comp, LinearMap.zero_apply]
      apply hkill
      have hq0 : q (((LieModule.toEnd ℂ L V ⁅z, (a : L)⁆) ^ r) w) = 0 := by
        rw [hpow, hr, LinearMap.zero_apply]
      exact (Submodule.Quotient.mk_eq_zero N.toSubmodule).mp hq0

end SolvableIdealNilpotency

end Xinghan.RingThresholdZeroSum
