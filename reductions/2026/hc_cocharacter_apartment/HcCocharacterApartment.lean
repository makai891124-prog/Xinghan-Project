import Mathlib

/-!
# Harish-Chandra Cocharacter Parabolic Filtrations, Ultrametric Cartan Slopes & Apartment Conjugacy

Standalone pure-`Mathlib` formalization in Lean 4 (compatible with Lean 4.28–4.36) for
the **Xinghan Project (星汉计划)** `reductions/2026/hc_cocharacter_apartment` module.

## Main Results

1. `hc_cocharacter_filtrations_apartment` (`Part 1` & `Part 2`):
   - **Parabolic filtration & Levi limit equivalence** over any `NontriviallyNormedField F`:
     In any closed subgroup `G ≤ GL_n(F)` containing the image of a matrix cocharacter
     `co(A, w, s) = A · diag(s^{w_i}) · A⁻¹`, preservation of the weight filtration
     `fil(A, w, k)` is equivalent to existence of the `s → 0` contraction limit
     `co(A, w, s) · g · co(A, w, s)⁻¹ → h ∈ G`; and identical filtrations `fil(A, w) = fil(B, z)`
     force `G`-conjugacy `h · co(B, z, s) · h⁻¹ = co(A, w, s)`.
   - **Ultrametric Cartan slope extraction & Bruhat–Tits apartment calibration** over any
     ultrametric `NontriviallyNormedField F`: faithful torus character lattices span `ℤ^r`,
     `K`-Cartan decompositions `co(A, w, π^{-k}) = left_k · diag(π^{⟨χ_i, lam_k⟩}) · right_k`
     have bounded slopes `|lam_{k,j} / k| ≤ C`, subsequential limits converge to an exact integer
     cocharacter `-d ∈ ℤ^r` permuting `w` via `⟨χ_u, d⟩ = w_{e(u)}`, match filtrations
     `fil(i, ⟨χ, d⟩) = fil(A, w)` at the compact limit `i ∈ K`, conjugate `co(A, w, s)` into the
     standard diagonal torus inside every closed subgroup `G ⊇ K`, and calibrate `K`-fixed
     apartment points `Y ∈ i • range(p)`.
2. `subsingleton_algebra_of_no_embedding` & `torus_injectivity_vacuous_of_no_embedding`:
   Formal multi-universe cardinal obstruction demonstrating why quantifying test `F`-algebras
   `(A : Type v)` in a universe strictly smaller than `(F : Type u)` (when no injective map
   `F → A` exists) forces every `F`-algebra `A : Type v` to be `Subsingleton`, making torus
   character injectivity vacuously hold even for `χ = 0` where `span_ℤ(range χ) = ⊥ ≠ ⊤`.
-/

noncomputable section

namespace Xinghan.HcCocharacterApartment

open Filter Polynomial

section Part1

variable {F : Type*} [NontriviallyNormedField F] {n : ℕ}

private lemma cont_finset_sum {X α : Type*} [TopologicalSpace X] [AddCommMonoid α]
    [TopologicalSpace α] [ContinuousAdd α] {ι : Type*} (s : Finset ι)
    (f : ι → X → α) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset {α β ι : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) (f : ι → α → β) (g : ι → β)
    (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun a => ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_mat_mul {X : Type*} [TopologicalSpace X]
    {f g : X → Matrix (Fin n) (Fin n) F} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x * g x) :=
  continuous_pi fun i => continuous_pi fun j => by
    simpa only [Matrix.mul_apply] using
      cont_finset_sum Finset.univ (fun k x => f x i k * g x k j) fun k _ =>
        ((continuous_apply k).comp ((continuous_apply i).comp hf)).mul
          ((continuous_apply j).comp ((continuous_apply k).comp hg))

private def coMat (A : (Matrix (Fin n) (Fin n) F)ˣ) (w : Fin n → ℤ) (s : F) : Matrix (Fin n) (Fin n) F :=
  (A : Matrix (Fin n) (Fin n) F) * Matrix.diagonal (fun i => s ^ w i) * (↑A⁻¹ : Matrix (Fin n) (Fin n) F)

private def filSub (A : (Matrix (Fin n) (Fin n) F)ˣ) (w : Fin n → ℤ) (k : ℤ) : Submodule F (Fin n → F) :=
  Submodule.span F {x : Fin n → F | ∃ i, k ≤ w i ∧ x = fun j => (A : Matrix (Fin n) (Fin n) F) j i}

private lemma nhdsWithin_zero_compl_neBot :
    (nhdsWithin (0 : F) ({0}ᶜ : Set F)).NeBot := by
  obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := F)
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx
    linarith
  let u : F := x⁻¹
  have hu0 : u ≠ 0 := inv_ne_zero hx0
  have hunorm : ‖u‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hx
  have ht : Tendsto (fun m : ℕ => u ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hunorm
  have hmem : ∀ m : ℕ, u ^ m ∈ ({0}ᶜ : Set F) := fun m => pow_ne_zero m hu0
  have htw : Tendsto (fun m : ℕ => u ^ m) atTop (nhdsWithin 0 ({0}ᶜ : Set F)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht (Eventually.of_forall hmem)
  exact htw.neBot

private lemma zpow_tendsto_zero_of_pos {d : ℤ} (hd : 0 < d) :
    Tendsto (fun s : F => s ^ d) (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds 0) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, d = (m : ℤ) ∧ 1 ≤ m := ⟨d.toNat, (Int.toNat_of_nonneg hd.le).symm, by omega⟩
  rw [hm.1]
  have hpow : Continuous fun s : F => s ^ m := continuous_pow m
  have h0 : (0 : F) ^ m = 0 := zero_pow (by omega)
  have ht0 : Tendsto (fun s : F => s ^ m) (nhds (0 : F)) (nhds ((0 : F) ^ m)) :=
    hpow.continuousAt.tendsto
  rw [h0] at ht0
  have ht : Tendsto (fun s : F => s ^ m) (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds 0) :=
    ht0.mono_left nhdsWithin_le_nhds
  exact ht.congr' (eventually_nhdsWithin_of_forall fun s _ => (zpow_natCast s m).symm)

private lemma eq_zero_of_zpow_mul_tendsto_of_neg {d : ℤ} (hd : d < 0) {c L : F}
    (ht : Tendsto (fun s : F => s ^ d * c) (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds L)) :
    c = 0 := by
  haveI : (nhdsWithin (0 : F) ({0}ᶜ : Set F)).NeBot := nhdsWithin_zero_compl_neBot
  have hd_pos : 0 < -d := neg_pos.mpr hd
  have hneg : Tendsto (fun s : F => s ^ (-d)) (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds 0) :=
    zpow_tendsto_zero_of_pos hd_pos
  have hprod : Tendsto (fun s : F => (s ^ d * c) * s ^ (-d)) (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds (L * 0)) :=
    ht.mul hneg
  rw [mul_zero] at hprod
  have heq : (fun s : F => (s ^ d * c) * s ^ (-d)) =ᶠ[nhdsWithin 0 ({0}ᶜ : Set F)] fun _ => c := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := hs
    calc (s ^ d * c) * s ^ (-d) = (s ^ d * s ^ (-d)) * c := by ring
      _ = s ^ (d + -d) * c := by rw [← zpow_add₀ hs0]
      _ = c := by simp
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' heq.symm) hprod

private lemma filSub_mem_iff (A : (Matrix (Fin n) (Fin n) F)ˣ) (w : Fin n → ℤ) (k : ℤ) (x : Fin n → F) :
    x ∈ filSub A w k ↔ ∀ i : Fin n, w i < k → ((↑A⁻¹ : Matrix (Fin n) (Fin n) F).mulVec x) i = 0 := by
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y ⟨i₀, hi₀, rfl⟩ i hi
      have hmul : ((↑A⁻¹ : Matrix (Fin n) (Fin n) F).mulVec (fun j => (A : Matrix (Fin n) (Fin n) F) j i₀)) i =
          ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * (A : Matrix (Fin n) (Fin n) F)) i i₀ := by
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      rw [hmul, Units.inv_mul]
      have hne : i ≠ i₀ := fun h => by subst h; omega
      simp [Matrix.one_apply, hne]
    · intro i _
      simp
    · intro y₁ y₂ _ _ ih₁ ih₂ i hi
      rw [Matrix.mulVec_add, Pi.add_apply, ih₁ i hi, ih₂ i hi, add_zero]
    · intro a y _ ih i hi
      rw [Matrix.mulVec_smul, Pi.smul_apply, ih i hi, smul_eq_mul, mul_zero]
  · intro hx
    let y : Fin n → F := (↑A⁻¹ : Matrix (Fin n) (Fin n) F).mulVec x
    have hxy : x = ∑ i : Fin n, y i • (fun j => (A : Matrix (Fin n) (Fin n) F) j i) := by
      have h1 : (A : Matrix (Fin n) (Fin n) F).mulVec y = x := by
        dsimp [y]
        rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      rw [← h1]
      ext j
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hxy]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hik : k ≤ w i
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hik, rfl⟩)
    · have hy0 : y i = 0 := hx i (lt_of_not_ge hik)
      rw [hy0, zero_smul]
      exact Submodule.zero_mem _

private lemma maps_filSub_iff (A B : (Matrix (Fin n) (Fin n) F)ˣ) (w z : Fin n → ℤ) (X : Matrix (Fin n) (Fin n) F) :
    (∀ k x, x ∈ filSub B z k → X.mulVec x ∈ filSub A w k) ↔
      ∀ i j : Fin n, w i < z j → ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * X * (B : Matrix (Fin n) (Fin n) F)) i j = 0 := by
  constructor
  · intro h i j hij
    have hcol : (fun l => (B : Matrix (Fin n) (Fin n) F) l j) ∈ filSub B z (z j) :=
      Submodule.subset_span ⟨j, le_rfl, rfl⟩
    have him := (filSub_mem_iff A w (z j) _).mp (h (z j) _ hcol) i hij
    have heq : ((↑A⁻¹ : Matrix (Fin n) (Fin n) F).mulVec (X.mulVec (fun l => (B : Matrix (Fin n) (Fin n) F) l j))) i =
        ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * X * (B : Matrix (Fin n) (Fin n) F)) i j := by
      rw [Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rwa [heq] at him
  · intro h k x hx
    rw [filSub_mem_iff] at hx ⊢
    intro i hi
    let y : Fin n → F := (↑B⁻¹ : Matrix (Fin n) (Fin n) F).mulVec x
    have hxy : x = (B : Matrix (Fin n) (Fin n) F).mulVec y := by
      dsimp [y]
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    have hcalc : ((↑A⁻¹ : Matrix (Fin n) (Fin n) F).mulVec (X.mulVec x)) i =
        (((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * X * (B : Matrix (Fin n) (Fin n) F)).mulVec y) i := by
      rw [hxy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hcalc]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hzj : z j < k
    · have hyj : y j = 0 := hx j hzj
      rw [hyj, mul_zero]
    · rw [h i j (lt_of_lt_of_le hi (not_lt.mp hzj)), zero_mul]

private lemma coMat_mul_inv (A : (Matrix (Fin n) (Fin n) F)ˣ) (w : Fin n → ℤ) {s : F} (hs : s ≠ 0) :
    coMat A w s * coMat A w s⁻¹ = 1 := by
  dsimp [coMat]
  have hdiag : Matrix.diagonal (fun i => s ^ w i) * Matrix.diagonal (fun i => s⁻¹ ^ w i) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have : (fun i : Fin n => s ^ w i * s⁻¹ ^ w i) = fun _ => (1 : F) := by
      ext i
      rw [inv_zpow, mul_inv_cancel₀ (zpow_ne_zero _ hs)]
    rw [this, Matrix.diagonal_one]
  calc (A : Matrix (Fin n) (Fin n) F) * Matrix.diagonal (fun i => s ^ w i) * (↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
        ((A : Matrix (Fin n) (Fin n) F) * Matrix.diagonal (fun i => s⁻¹ ^ w i) * (↑A⁻¹ : Matrix (Fin n) (Fin n) F))
      = (A : Matrix (Fin n) (Fin n) F) * (Matrix.diagonal (fun i => s ^ w i) * ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * (A : Matrix (Fin n) (Fin n) F)) *
          Matrix.diagonal (fun i => s⁻¹ ^ w i)) * (↑A⁻¹ : Matrix (Fin n) (Fin n) F) := by noncomm_ring
    _ = (A : Matrix (Fin n) (Fin n) F) * (Matrix.diagonal (fun i => s ^ w i) * Matrix.diagonal (fun i => s⁻¹ ^ w i)) *
          (↑A⁻¹ : Matrix (Fin n) (Fin n) F) := by rw [Units.inv_mul, Matrix.mul_one]
    _ = 1 := by rw [hdiag, Matrix.mul_one, Units.mul_inv]

private lemma conj_entry_eq (A B : (Matrix (Fin n) (Fin n) F)ˣ) (w z : Fin n → ℤ) (X : Matrix (Fin n) (Fin n) F)
    {s : F} (hs : s ≠ 0) (i j : Fin n) :
    ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * (coMat A w s * X * coMat B z s⁻¹) * (B : Matrix (Fin n) (Fin n) F)) i j =
      s ^ (w i - z j) * ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * X * (B : Matrix (Fin n) (Fin n) F)) i j := by
  dsimp [coMat]
  have hmid : (↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
      (((A : Matrix (Fin n) (Fin n) F) * Matrix.diagonal (fun u => s ^ w u) * (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) * X *
        ((B : Matrix (Fin n) (Fin n) F) * Matrix.diagonal (fun u => s⁻¹ ^ z u) * (↑B⁻¹ : Matrix (Fin n) (Fin n) F))) * (B : Matrix (Fin n) (Fin n) F) =
      Matrix.diagonal (fun u => s ^ w u) * ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * X * (B : Matrix (Fin n) (Fin n) F)) *
        Matrix.diagonal (fun u => s⁻¹ ^ z u) := by
    calc (↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
          (((A : Matrix (Fin n) (Fin n) F) * Matrix.diagonal (fun u => s ^ w u) * (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) * X *
            ((B : Matrix (Fin n) (Fin n) F) * Matrix.diagonal (fun u => s⁻¹ ^ z u) * (↑B⁻¹ : Matrix (Fin n) (Fin n) F))) * (B : Matrix (Fin n) (Fin n) F)
        = ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * (A : Matrix (Fin n) (Fin n) F)) * Matrix.diagonal (fun u => s ^ w u) *
            ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * X * (B : Matrix (Fin n) (Fin n) F)) * Matrix.diagonal (fun u => s⁻¹ ^ z u) *
            ((↑B⁻¹ : Matrix (Fin n) (Fin n) F) * (B : Matrix (Fin n) (Fin n) F)) := by noncomm_ring
      _ = Matrix.diagonal (fun u => s ^ w u) * ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * X * (B : Matrix (Fin n) (Fin n) F)) *
            Matrix.diagonal (fun u => s⁻¹ ^ z u) := by
          rw [Units.inv_mul, Units.inv_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hmid]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [inv_zpow, ← zpow_neg, sub_eq_add_neg, zpow_add₀ hs]
  ring

private lemma tendsto_mat_iff {α : Type*} {l : Filter α} {f : α → Matrix (Fin n) (Fin n) F} {L : Matrix (Fin n) (Fin n) F} :
    Tendsto f l (nhds L) ↔ ∀ i j : Fin n, Tendsto (fun a => f a i j) l (nhds (L i j)) := by
  let e : Matrix (Fin n) (Fin n) F ≃ₜ (Fin n → Fin n → F) := Homeomorph.refl _
  rw [e.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  exact forall_congr' fun _ => tendsto_pi_nhds

private lemma tendsto_conj_of_upper (A B : (Matrix (Fin n) (Fin n) F)ˣ) (w z : Fin n → ℤ) (X : Matrix (Fin n) (Fin n) F)
    (hupper : ∀ i j : Fin n, w i < z j → ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * X * (B : Matrix (Fin n) (Fin n) F)) i j = 0) :
    Tendsto (fun s : F => coMat A w s * X * coMat B z s⁻¹)
      (nhdsWithin 0 ({0}ᶜ : Set F))
      (nhds ((A : Matrix (Fin n) (Fin n) F) *
        Matrix.of (fun i j => if w i = z j then ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * X * (B : Matrix (Fin n) (Fin n) F)) i j else 0) *
        (↑B⁻¹ : Matrix (Fin n) (Fin n) F))) := by
  let C : Matrix (Fin n) (Fin n) F := (↑A⁻¹ : Matrix (Fin n) (Fin n) F) * X * (B : Matrix (Fin n) (Fin n) F)
  let C₀ : Matrix (Fin n) (Fin n) F := Matrix.of (fun i j => if w i = z j then C i j else 0)
  have hinner : Tendsto (fun s : F => (↑A⁻¹ : Matrix (Fin n) (Fin n) F) * (coMat A w s * X * coMat B z s⁻¹) * (B : Matrix (Fin n) (Fin n) F))
      (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds C₀) := by
    rw [tendsto_mat_iff]
    intro i j
    have hcongr : (fun s : F => ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * (coMat A w s * X * coMat B z s⁻¹) * (B : Matrix (Fin n) (Fin n) F)) i j)
        =ᶠ[nhdsWithin 0 ({0}ᶜ : Set F)] fun s => s ^ (w i - z j) * C i j := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact conj_entry_eq A B w z X hs i j
    rw [tendsto_congr' hcongr]
    dsimp [C₀, Matrix.of_apply]
    rcases lt_trichotomy (w i) (z j) with hlt | heq | hgt
    · rw [if_neg hlt.ne]
      have h0 : C i j = 0 := hupper i j hlt
      simp_rw [h0, mul_zero]
      exact tendsto_const_nhds
    · rw [if_pos heq, heq, sub_self]
      simp only [zpow_zero, one_mul]
      exact tendsto_const_nhds
    · rw [if_neg hgt.ne']
      have hpos : 0 < w i - z j := sub_pos.mpr hgt
      simpa using (zpow_tendsto_zero_of_pos (F := F) hpos).mul_const (C i j)
  have hmul : Continuous fun Y : Matrix (Fin n) (Fin n) F => (A : Matrix (Fin n) (Fin n) F) * Y * (↑B⁻¹ : Matrix (Fin n) (Fin n) F) :=
    continuous_mat_mul (continuous_mat_mul continuous_const continuous_id) continuous_const
  have h2 := hmul.continuousAt.tendsto.comp hinner
  refine h2.congr (fun s => ?_)
  dsimp
  calc (A : Matrix (Fin n) (Fin n) F) * ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * (coMat A w s * X * coMat B z s⁻¹) * (B : Matrix (Fin n) (Fin n) F)) * (↑B⁻¹ : Matrix (Fin n) (Fin n) F)
      = ((A : Matrix (Fin n) (Fin n) F) * (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) * (coMat A w s * X * coMat B z s⁻¹) *
          ((B : Matrix (Fin n) (Fin n) F) * (↑B⁻¹ : Matrix (Fin n) (Fin n) F)) := by noncomm_ring
    _ = coMat A w s * X * coMat B z s⁻¹ := by rw [Units.mul_inv, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]

private lemma tendsto_units_of_val_inv {α : Type*} {l : Filter α}
    {f : α → (Matrix (Fin n) (Fin n) F)ˣ} {h : (Matrix (Fin n) (Fin n) F)ˣ}
    (h1 : Tendsto (fun a => (f a : Matrix (Fin n) (Fin n) F)) l (nhds (h : Matrix (Fin n) (Fin n) F)))
    (h2 : Tendsto (fun a => (↑(f a)⁻¹ : Matrix (Fin n) (Fin n) F)) l (nhds (↑h⁻¹ : Matrix (Fin n) (Fin n) F))) :
    Tendsto f l (nhds h) := by
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
  refine Tendsto.prodMk_nhds h1 ?_
  have hop : Continuous (MulOpposite.op : Matrix (Fin n) (Fin n) F → (Matrix (Fin n) (Fin n) F)ᵐᵒᵖ) := MulOpposite.continuous_op
  exact hop.continuousAt.tendsto.comp h2

theorem part1_main (G : Subgroup (Matrix (Fin n) (Fin n) F)ˣ) (hG : IsClosed (G : Set (Matrix (Fin n) (Fin n) F)ˣ))
    (A B : (Matrix (Fin n) (Fin n) F)ˣ) (w z : Fin n → ℤ)
    (hA : ∀ s : F, s ≠ 0 → ∃ g ∈ G, (g : Matrix (Fin n) (Fin n) F) = coMat A w s)
    (hB : ∀ s : F, s ≠ 0 → ∃ g ∈ G, (g : Matrix (Fin n) (Fin n) F) = coMat B z s) :
    (∀ g ∈ G,
      (∀ k x, x ∈ filSub A w k → (g : Matrix (Fin n) (Fin n) F).mulVec x ∈ filSub A w k) ↔
      ∃ h ∈ G, Tendsto (fun s : F => coMat A w s * (g : Matrix (Fin n) (Fin n) F) * coMat A w s⁻¹)
        (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds (h : Matrix (Fin n) (Fin n) F))) ∧
    ((∀ k, filSub A w k = filSub B z k) →
      ∃ h ∈ G,
        Tendsto (fun s : F => coMat A w s * coMat B z s⁻¹)
          (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds (h : Matrix (Fin n) (Fin n) F)) ∧
        Tendsto (fun s : F => coMat A w s * (h : Matrix (Fin n) (Fin n) F) * coMat A w s⁻¹)
          (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds (1 : Matrix (Fin n) (Fin n) F)) ∧
        ∀ s : F, (h : Matrix (Fin n) (Fin n) F) * coMat B z s * (↑h⁻¹ : Matrix (Fin n) (Fin n) F) = coMat A w s) := by
  haveI : (nhdsWithin (0 : F) ({0}ᶜ : Set F)).NeBot := nhdsWithin_zero_compl_neBot
  constructor
  · intro g hgG
    constructor
    · intro hpres
      have hup1 : ∀ i j : Fin n, w i < w j → ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * (g : Matrix (Fin n) (Fin n) F) * (A : Matrix (Fin n) (Fin n) F)) i j = 0 :=
        (maps_filSub_iff A A w w (g : Matrix (Fin n) (Fin n) F)).mp hpres
      have hpres_inv : ∀ k x, x ∈ filSub A w k → (↑g⁻¹ : Matrix (Fin n) (Fin n) F).mulVec x ∈ filSub A w k := by
        intro k
        let L : filSub A w k →ₗ[F] filSub A w k :=
          (Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) F)).restrict (hpres k)
        have hinj : Function.Injective L := by
          intro u v huv
          apply Subtype.ext
          have hv : (g : Matrix (Fin n) (Fin n) F).mulVec u.1 = (g : Matrix (Fin n) (Fin n) F).mulVec v.1 := congrArg Subtype.val huv
          have h2 := congrArg (Matrix.mulVec (↑g⁻¹ : Matrix (Fin n) (Fin n) F)) hv
          simpa [Matrix.mulVec_mulVec, Units.inv_mul] using h2
        have hsurj : Function.Surjective L := LinearMap.surjective_of_injective hinj
        intro x hx
        obtain ⟨u, hu⟩ := hsurj ⟨x, hx⟩
        have hux : (g : Matrix (Fin n) (Fin n) F).mulVec u.1 = x := congrArg Subtype.val hu
        have h2 : (↑g⁻¹ : Matrix (Fin n) (Fin n) F).mulVec x = u.1 := by
          rw [← hux, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
        rw [h2]
        exact u.2
      have hup2 : ∀ i j : Fin n, w i < w j → ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * (↑g⁻¹ : Matrix (Fin n) (Fin n) F) * (A : Matrix (Fin n) (Fin n) F)) i j = 0 :=
        (maps_filSub_iff A A w w (↑g⁻¹ : Matrix (Fin n) (Fin n) F)).mp hpres_inv
      let H₁ : Matrix (Fin n) (Fin n) F := (A : Matrix (Fin n) (Fin n) F) *
        Matrix.of (fun i j => if w i = w j then ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * (g : Matrix (Fin n) (Fin n) F) * (A : Matrix (Fin n) (Fin n) F)) i j else 0) *
        (↑A⁻¹ : Matrix (Fin n) (Fin n) F)
      let H₂ : Matrix (Fin n) (Fin n) F := (A : Matrix (Fin n) (Fin n) F) *
        Matrix.of (fun i j => if w i = w j then ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * (↑g⁻¹ : Matrix (Fin n) (Fin n) F) * (A : Matrix (Fin n) (Fin n) F)) i j else 0) *
        (↑A⁻¹ : Matrix (Fin n) (Fin n) F)
      have ht₁ := tendsto_conj_of_upper A A w w (g : Matrix (Fin n) (Fin n) F) hup1
      have ht₂ := tendsto_conj_of_upper A A w w (↑g⁻¹ : Matrix (Fin n) (Fin n) F) hup2
      have hprod1 : H₁ * H₂ = 1 := by
        have hm : Tendsto (fun s : F => (coMat A w s * (g : Matrix (Fin n) (Fin n) F) * coMat A w s⁻¹) *
            (coMat A w s * (↑g⁻¹ : Matrix (Fin n) (Fin n) F) * coMat A w s⁻¹))
            (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds (H₁ * H₂)) := ht₁.mul ht₂
        have hev : (fun s : F => (coMat A w s * (g : Matrix (Fin n) (Fin n) F) * coMat A w s⁻¹) *
            (coMat A w s * (↑g⁻¹ : Matrix (Fin n) (Fin n) F) * coMat A w s⁻¹)) =ᶠ[nhdsWithin 0 ({0}ᶜ : Set F)]
            fun _ => (1 : Matrix (Fin n) (Fin n) F) := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hc := coMat_mul_inv A w (inv_ne_zero hs)
          rw [inv_inv] at hc
          calc (coMat A w s * (g : Matrix (Fin n) (Fin n) F) * coMat A w s⁻¹) *
                (coMat A w s * (↑g⁻¹ : Matrix (Fin n) (Fin n) F) * coMat A w s⁻¹)
              = coMat A w s * (g : Matrix (Fin n) (Fin n) F) * (coMat A w s⁻¹ * coMat A w s) *
                  (↑g⁻¹ : Matrix (Fin n) (Fin n) F) * coMat A w s⁻¹ := by noncomm_ring
            _ = coMat A w s * ((g : Matrix (Fin n) (Fin n) F) * (↑g⁻¹ : Matrix (Fin n) (Fin n) F)) * coMat A w s⁻¹ := by
                rw [hc, Matrix.mul_one, Matrix.mul_assoc (coMat A w s)]
            _ = 1 := by rw [Units.mul_inv, Matrix.mul_one, coMat_mul_inv A w hs]
        exact tendsto_nhds_unique hm (tendsto_const_nhds.congr' hev.symm)
      have hprod2 : H₂ * H₁ = 1 := by
        have hm : Tendsto (fun s : F => (coMat A w s * (↑g⁻¹ : Matrix (Fin n) (Fin n) F) * coMat A w s⁻¹) *
            (coMat A w s * (g : Matrix (Fin n) (Fin n) F) * coMat A w s⁻¹))
            (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds (H₂ * H₁)) := ht₂.mul ht₁
        have hev : (fun s : F => (coMat A w s * (↑g⁻¹ : Matrix (Fin n) (Fin n) F) * coMat A w s⁻¹) *
            (coMat A w s * (g : Matrix (Fin n) (Fin n) F) * coMat A w s⁻¹)) =ᶠ[nhdsWithin 0 ({0}ᶜ : Set F)]
            fun _ => (1 : Matrix (Fin n) (Fin n) F) := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hc := coMat_mul_inv A w (inv_ne_zero hs)
          rw [inv_inv] at hc
          calc (coMat A w s * (↑g⁻¹ : Matrix (Fin n) (Fin n) F) * coMat A w s⁻¹) *
                (coMat A w s * (g : Matrix (Fin n) (Fin n) F) * coMat A w s⁻¹)
              = coMat A w s * (↑g⁻¹ : Matrix (Fin n) (Fin n) F) * (coMat A w s⁻¹ * coMat A w s) *
                  (g : Matrix (Fin n) (Fin n) F) * coMat A w s⁻¹ := by noncomm_ring
            _ = coMat A w s * ((↑g⁻¹ : Matrix (Fin n) (Fin n) F) * (g : Matrix (Fin n) (Fin n) F)) * coMat A w s⁻¹ := by
                rw [hc, Matrix.mul_one, Matrix.mul_assoc (coMat A w s)]
            _ = 1 := by rw [Units.inv_mul, Matrix.mul_one, coMat_mul_inv A w hs]
        exact tendsto_nhds_unique hm (tendsto_const_nhds.congr' hev.symm)
      let h : (Matrix (Fin n) (Fin n) F)ˣ := ⟨H₁, H₂, hprod1, hprod2⟩
      have u_exists : ∀ s : F, ∃ u : (Matrix (Fin n) (Fin n) F)ˣ,
          (s ≠ 0 → u ∈ G ∧ (u : Matrix (Fin n) (Fin n) F) = coMat A w s * (g : Matrix (Fin n) (Fin n) F) * coMat A w s⁻¹ ∧
            (↑u⁻¹ : Matrix (Fin n) (Fin n) F) = coMat A w s * (↑g⁻¹ : Matrix (Fin n) (Fin n) F) * coMat A w s⁻¹) := by
        intro s
        by_cases hs : s = 0
        · exact ⟨1, fun hne => False.elim (hne hs)⟩
        · obtain ⟨c₁, hc₁G, hc₁⟩ := hA s hs
          have hc₁_inv : (↑c₁⁻¹ : Matrix (Fin n) (Fin n) F) = coMat A w s⁻¹ := by
            have hmul : (c₁ : Matrix (Fin n) (Fin n) F) * coMat A w s⁻¹ = 1 := by
              rw [hc₁]
              exact coMat_mul_inv A w hs
            calc (↑c₁⁻¹ : Matrix (Fin n) (Fin n) F) = (↑c₁⁻¹ : Matrix (Fin n) (Fin n) F) * ((c₁ : Matrix (Fin n) (Fin n) F) * coMat A w s⁻¹) := by
                  rw [hmul, Matrix.mul_one]
              _ = ((↑c₁⁻¹ : Matrix (Fin n) (Fin n) F) * (c₁ : Matrix (Fin n) (Fin n) F)) * coMat A w s⁻¹ := by rw [Matrix.mul_assoc]
              _ = coMat A w s⁻¹ := by rw [Units.inv_mul, Matrix.one_mul]
          refine ⟨c₁ * g * c₁⁻¹, fun _ => ⟨G.mul_mem (G.mul_mem hc₁G hgG) (G.inv_mem hc₁G), ?_, ?_⟩⟩
          · simp [Units.val_mul, hc₁, hc₁_inv]
          · have : (c₁ * g * c₁⁻¹)⁻¹ = c₁ * g⁻¹ * c₁⁻¹ := by group
            rw [this]
            simp [Units.val_mul, hc₁, hc₁_inv]
      choose u hu using u_exists
      have htu : Tendsto u (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds h) := by
        refine tendsto_units_of_val_inv (ht₁.congr' ?_) (ht₂.congr' ?_)
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact ((hu s hs).2.1).symm
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact ((hu s hs).2.2).symm
      have hhG : h ∈ G := hG.mem_of_tendsto htu (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (hu s hs).1)
      exact ⟨h, hhG, ht₁⟩
    · rintro ⟨h, _, ht⟩
      rw [maps_filSub_iff]
      intro i j hij
      have hmul : Continuous fun Y : Matrix (Fin n) (Fin n) F => (↑A⁻¹ : Matrix (Fin n) (Fin n) F) * Y * (A : Matrix (Fin n) (Fin n) F) :=
        continuous_mat_mul (continuous_mat_mul continuous_const continuous_id) continuous_const
      have ht' := (tendsto_mat_iff.mp (hmul.continuousAt.tendsto.comp ht)) i j
      have hcongr : (fun s : F => (((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * (coMat A w s * (g : Matrix (Fin n) (Fin n) F) * coMat A w s⁻¹) *
          (A : Matrix (Fin n) (Fin n) F)) i j)) =ᶠ[nhdsWithin 0 ({0}ᶜ : Set F)]
          fun s => s ^ (w i - w j) * ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * (g : Matrix (Fin n) (Fin n) F) * (A : Matrix (Fin n) (Fin n) F)) i j := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact conj_entry_eq A A w w (g : Matrix (Fin n) (Fin n) F) hs i j
      exact eq_zero_of_zpow_mul_tendsto_of_neg (sub_neg.mpr hij) (ht'.congr' hcongr)
  · intro hfil
    have hup1 : ∀ i j : Fin n, w i < z j → ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * (1 : Matrix (Fin n) (Fin n) F) * (B : Matrix (Fin n) (Fin n) F)) i j = 0 := by
      refine (maps_filSub_iff A B w z 1).mp ?_
      intro k x hx
      rw [Matrix.one_mulVec, hfil k]
      exact hx
    have hup2 : ∀ j i : Fin n, z j < w i → ((↑B⁻¹ : Matrix (Fin n) (Fin n) F) * (1 : Matrix (Fin n) (Fin n) F) * (A : Matrix (Fin n) (Fin n) F)) j i = 0 := by
      refine (maps_filSub_iff B A z w 1).mp ?_
      intro k x hx
      rw [Matrix.one_mulVec, ← hfil k]
      exact hx
    let C₁ : Matrix (Fin n) (Fin n) F := (↑A⁻¹ : Matrix (Fin n) (Fin n) F) * (1 : Matrix (Fin n) (Fin n) F) * (B : Matrix (Fin n) (Fin n) F)
    let C₂ : Matrix (Fin n) (Fin n) F := (↑B⁻¹ : Matrix (Fin n) (Fin n) F) * (1 : Matrix (Fin n) (Fin n) F) * (A : Matrix (Fin n) (Fin n) F)
    let C₁0 : Matrix (Fin n) (Fin n) F := Matrix.of (fun i j => if w i = z j then C₁ i j else 0)
    let C₂0 : Matrix (Fin n) (Fin n) F := Matrix.of (fun j i => if z j = w i then C₂ j i else 0)
    let H₁ : Matrix (Fin n) (Fin n) F := (A : Matrix (Fin n) (Fin n) F) * C₁0 * (↑B⁻¹ : Matrix (Fin n) (Fin n) F)
    let H₂ : Matrix (Fin n) (Fin n) F := (B : Matrix (Fin n) (Fin n) F) * C₂0 * (↑A⁻¹ : Matrix (Fin n) (Fin n) F)
    have ht₁ : Tendsto (fun s : F => coMat A w s * coMat B z s⁻¹)
        (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds H₁) :=
      (tendsto_conj_of_upper A B w z 1 hup1).congr (fun s => by rw [Matrix.mul_one])
    have ht₂ : Tendsto (fun s : F => coMat B z s * coMat A w s⁻¹)
        (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds H₂) :=
      (tendsto_conj_of_upper B A z w 1 hup2).congr (fun s => by rw [Matrix.mul_one])
    have hprod1 : H₁ * H₂ = 1 := by
      have hm := ht₁.mul ht₂
      have hev : (fun s : F => (coMat A w s * coMat B z s⁻¹) * (coMat B z s * coMat A w s⁻¹))
          =ᶠ[nhdsWithin 0 ({0}ᶜ : Set F)] fun _ => (1 : Matrix (Fin n) (Fin n) F) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hcB := coMat_mul_inv B z (inv_ne_zero hs)
        rw [inv_inv] at hcB
        calc (coMat A w s * coMat B z s⁻¹) * (coMat B z s * coMat A w s⁻¹)
            = coMat A w s * (coMat B z s⁻¹ * coMat B z s) * coMat A w s⁻¹ := by noncomm_ring
          _ = 1 := by rw [hcB, Matrix.mul_one, coMat_mul_inv A w hs]
      exact tendsto_nhds_unique hm (tendsto_const_nhds.congr' hev.symm)
    have hprod2 : H₂ * H₁ = 1 := by
      have hm := ht₂.mul ht₁
      have hev : (fun s : F => (coMat B z s * coMat A w s⁻¹) * (coMat A w s * coMat B z s⁻¹))
          =ᶠ[nhdsWithin 0 ({0}ᶜ : Set F)] fun _ => (1 : Matrix (Fin n) (Fin n) F) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hcA := coMat_mul_inv A w (inv_ne_zero hs)
        rw [inv_inv] at hcA
        calc (coMat B z s * coMat A w s⁻¹) * (coMat A w s * coMat B z s⁻¹)
            = coMat B z s * (coMat A w s⁻¹ * coMat A w s) * coMat B z s⁻¹ := by noncomm_ring
          _ = 1 := by rw [hcA, Matrix.mul_one, coMat_mul_inv B z hs]
      exact tendsto_nhds_unique hm (tendsto_const_nhds.congr' hev.symm)
    let h : (Matrix (Fin n) (Fin n) F)ˣ := ⟨H₁, H₂, hprod1, hprod2⟩
    have u_exists : ∀ s : F, ∃ u : (Matrix (Fin n) (Fin n) F)ˣ,
        (s ≠ 0 → u ∈ G ∧ (u : Matrix (Fin n) (Fin n) F) = coMat A w s * coMat B z s⁻¹ ∧
          (↑u⁻¹ : Matrix (Fin n) (Fin n) F) = coMat B z s * coMat A w s⁻¹) := by
      intro s
      by_cases hs : s = 0
      · exact ⟨1, fun hne => False.elim (hne hs)⟩
      · obtain ⟨a, haG, ha⟩ := hA s hs
        obtain ⟨b, hbG, hb⟩ := hB s hs
        have ha_inv : (↑a⁻¹ : Matrix (Fin n) (Fin n) F) = coMat A w s⁻¹ := by
          have hmul : (a : Matrix (Fin n) (Fin n) F) * coMat A w s⁻¹ = 1 := by rw [ha]; exact coMat_mul_inv A w hs
          calc (↑a⁻¹ : Matrix (Fin n) (Fin n) F) = (↑a⁻¹ : Matrix (Fin n) (Fin n) F) * ((a : Matrix (Fin n) (Fin n) F) * coMat A w s⁻¹) := by
                rw [hmul, Matrix.mul_one]
            _ = ((↑a⁻¹ : Matrix (Fin n) (Fin n) F) * (a : Matrix (Fin n) (Fin n) F)) * coMat A w s⁻¹ := by rw [Matrix.mul_assoc]
            _ = coMat A w s⁻¹ := by rw [Units.inv_mul, Matrix.one_mul]
        have hb_inv : (↑b⁻¹ : Matrix (Fin n) (Fin n) F) = coMat B z s⁻¹ := by
          have hmul : (b : Matrix (Fin n) (Fin n) F) * coMat B z s⁻¹ = 1 := by rw [hb]; exact coMat_mul_inv B z hs
          calc (↑b⁻¹ : Matrix (Fin n) (Fin n) F) = (↑b⁻¹ : Matrix (Fin n) (Fin n) F) * ((b : Matrix (Fin n) (Fin n) F) * coMat B z s⁻¹) := by
                rw [hmul, Matrix.mul_one]
            _ = ((↑b⁻¹ : Matrix (Fin n) (Fin n) F) * (b : Matrix (Fin n) (Fin n) F)) * coMat B z s⁻¹ := by rw [Matrix.mul_assoc]
            _ = coMat B z s⁻¹ := by rw [Units.inv_mul, Matrix.one_mul]
        refine ⟨a * b⁻¹, fun _ => ⟨G.mul_mem haG (G.inv_mem hbG), ?_, ?_⟩⟩
        · simp [Units.val_mul, ha, hb_inv]
        · have : (a * b⁻¹)⁻¹ = b * a⁻¹ := by group
          rw [this]
          simp [Units.val_mul, hb, ha_inv]
    choose u hu using u_exists
    have htu : Tendsto u (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds h) := by
      refine tendsto_units_of_val_inv (ht₁.congr' ?_) (ht₂.congr' ?_)
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact ((hu s hs).2.1).symm
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact ((hu s hs).2.2).symm
    have hhG : h ∈ G := hG.mem_of_tendsto htu (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hu s hs).1)
    have hAH : (↑A⁻¹ : Matrix (Fin n) (Fin n) F) * H₁ * (A : Matrix (Fin n) (Fin n) F) = C₁0 * C₂ := by
      dsimp [H₁, C₂]
      calc (↑A⁻¹ : Matrix (Fin n) (Fin n) F) * ((A : Matrix (Fin n) (Fin n) F) * C₁0 * (↑B⁻¹ : Matrix (Fin n) (Fin n) F)) * (A : Matrix (Fin n) (Fin n) F)
          = ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * (A : Matrix (Fin n) (Fin n) F)) * C₁0 * ((↑B⁻¹ : Matrix (Fin n) (Fin n) F) * (1 : Matrix (Fin n) (Fin n) F) * (A : Matrix (Fin n) (Fin n) F)) := by
            noncomm_ring
        _ = C₁0 * ((↑B⁻¹ : Matrix (Fin n) (Fin n) F) * (1 : Matrix (Fin n) (Fin n) F) * (A : Matrix (Fin n) (Fin n) F)) := by
            rw [Units.inv_mul, Matrix.one_mul]
    have hC₁C₂ : C₁ * C₂ = 1 := by
      dsimp [C₁, C₂]
      calc ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * (1 : Matrix (Fin n) (Fin n) F) * (B : Matrix (Fin n) (Fin n) F)) *
            ((↑B⁻¹ : Matrix (Fin n) (Fin n) F) * (1 : Matrix (Fin n) (Fin n) F) * (A : Matrix (Fin n) (Fin n) F))
          = (↑A⁻¹ : Matrix (Fin n) (Fin n) F) * ((B : Matrix (Fin n) (Fin n) F) * (↑B⁻¹ : Matrix (Fin n) (Fin n) F)) * (A : Matrix (Fin n) (Fin n) F) := by noncomm_ring
        _ = 1 := by rw [Units.mul_inv, Matrix.mul_one, Units.inv_mul]
    have hupH : ∀ i l : Fin n, w i < w l → ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * H₁ * (A : Matrix (Fin n) (Fin n) F)) i l = 0 := by
      intro i l hil
      rw [hAH, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      dsimp [C₁0, Matrix.of_apply]
      by_cases hwz : w i = z j
      · rw [if_pos hwz]
        have h0 : C₂ j l = 0 := hup2 j l (by omega)
        rw [h0, mul_zero]
      · rw [if_neg hwz, zero_mul]
    have hdiagH : Matrix.of (fun i l => if w i = w l then ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * H₁ * (A : Matrix (Fin n) (Fin n) F)) i l else 0) =
        (1 : Matrix (Fin n) (Fin n) F) := by
      ext i l
      rw [hAH]
      dsimp
      by_cases hwl : w i = w l
      · rw [if_pos hwl]
        have hsum : (C₁0 * C₂) i l = (C₁ * C₂) i l := by
          simp only [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp [C₁0, Matrix.of_apply]
          rcases lt_trichotomy (w i) (z j) with h1 | h2 | h3
          · rw [if_neg h1.ne]
            have h0 : C₁ i j = 0 := hup1 i j h1
            rw [h0]
          · rw [if_pos h2]
          · rw [if_neg h3.ne']
            have h0 : C₂ j l = 0 := hup2 j l (by omega)
            rw [h0, mul_zero, mul_zero]
        rw [hsum, hC₁C₂]
      · rw [if_neg hwl]
        have hne : i ≠ l := fun e => hwl (e ▸ rfl)
        simp [Matrix.one_apply, hne]
    have ht_one : Tendsto (fun s : F => coMat A w s * H₁ * coMat A w s⁻¹)
        (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds (1 : Matrix (Fin n) (Fin n) F)) := by
      have ht0 := tendsto_conj_of_upper A A w w H₁ hupH
      rw [hdiagH, Matrix.mul_one, Units.mul_inv] at ht0
      exact ht0
    have hC₀_inv : C₁0 * C₂0 = 1 := by
      have h1 : (↑A⁻¹ : Matrix (Fin n) (Fin n) F) * (H₁ * H₂) * (A : Matrix (Fin n) (Fin n) F) = C₁0 * C₂0 := by
        dsimp [H₁, H₂]
        calc (↑A⁻¹ : Matrix (Fin n) (Fin n) F) * (((A : Matrix (Fin n) (Fin n) F) * C₁0 * (↑B⁻¹ : Matrix (Fin n) (Fin n) F)) *
              ((B : Matrix (Fin n) (Fin n) F) * C₂0 * (↑A⁻¹ : Matrix (Fin n) (Fin n) F))) * (A : Matrix (Fin n) (Fin n) F)
            = ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * (A : Matrix (Fin n) (Fin n) F)) * C₁0 * ((↑B⁻¹ : Matrix (Fin n) (Fin n) F) * (B : Matrix (Fin n) (Fin n) F)) *
                C₂0 * ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * (A : Matrix (Fin n) (Fin n) F)) := by noncomm_ring
          _ = C₁0 * C₂0 := by
              simp only [Units.inv_mul, Matrix.one_mul, Matrix.mul_one]
      rw [← h1, hprod1, Matrix.mul_one, Units.inv_mul]
    have hintertwine : ∀ s : F, H₁ * coMat B z s * H₂ = coMat A w s := by
      intro s
      have hcomm : C₁0 * Matrix.diagonal (fun j => s ^ z j) =
          Matrix.diagonal (fun i => s ^ w i) * C₁0 := by
        ext i j
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
        dsimp [C₁0, Matrix.of_apply]
        by_cases hwz : w i = z j
        · rw [if_pos hwz, hwz, mul_comm]
        · rw [if_neg hwz, zero_mul, mul_zero]
      dsimp [H₁, H₂, coMat]
      calc ((A : Matrix (Fin n) (Fin n) F) * C₁0 * (↑B⁻¹ : Matrix (Fin n) (Fin n) F)) *
            ((B : Matrix (Fin n) (Fin n) F) * Matrix.diagonal (fun j => s ^ z j) * (↑B⁻¹ : Matrix (Fin n) (Fin n) F)) *
            ((B : Matrix (Fin n) (Fin n) F) * C₂0 * (↑A⁻¹ : Matrix (Fin n) (Fin n) F))
          = (A : Matrix (Fin n) (Fin n) F) * (C₁0 * ((↑B⁻¹ : Matrix (Fin n) (Fin n) F) * (B : Matrix (Fin n) (Fin n) F)) *
              Matrix.diagonal (fun j => s ^ z j) * ((↑B⁻¹ : Matrix (Fin n) (Fin n) F) * (B : Matrix (Fin n) (Fin n) F)) * C₂0) *
              (↑A⁻¹ : Matrix (Fin n) (Fin n) F) := by noncomm_ring
        _ = (A : Matrix (Fin n) (Fin n) F) * ((C₁0 * Matrix.diagonal (fun j => s ^ z j)) * C₂0) *
              (↑A⁻¹ : Matrix (Fin n) (Fin n) F) := by
              simp only [Units.inv_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
        _ = (A : Matrix (Fin n) (Fin n) F) * (Matrix.diagonal (fun i => s ^ w i) * (C₁0 * C₂0)) *
              (↑A⁻¹ : Matrix (Fin n) (Fin n) F) := by
              rw [hcomm]
              simp only [Matrix.mul_assoc]
        _ = (A : Matrix (Fin n) (Fin n) F) * Matrix.diagonal (fun i => s ^ w i) * (↑A⁻¹ : Matrix (Fin n) (Fin n) F) := by
              rw [hC₀_inv, Matrix.mul_one]
    exact ⟨h, hhG, ht₁, ht_one, hintertwine⟩

end Part1

section Part2

private lemma span_chi_eq_top.{u} (F : Type u) [Field F] (r n : ℕ) (χ : Fin n → Fin r → ℤ)
    (hinj : ∀ (A : Type u) [CommRing A] [Algebra F A],
      Function.Injective (fun t : Fin r → Aˣ => fun i : Fin n => ∏ j, (t j) ^ (χ i j))) :
    Submodule.span ℤ (Set.range χ) = ⊤ := by
  classical
  let L : Submodule ℤ (Fin r → ℤ) := Submodule.span ℤ (Set.range χ)
  have hQ_ortho_zero : ∀ v : Fin r → ℤ, (∀ i : Fin n, ∑ j : Fin r, χ i j * v j = 0) → v = 0 := by
    intro v hv
    let u : (RatFunc F)ˣ := Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero
    let t : Fin r → (RatFunc F)ˣ := fun j => u ^ (v j)
    have hprod : (fun i : Fin n => ∏ j : Fin r, (t j) ^ (χ i j)) =
        (fun i : Fin n => ∏ j : Fin r, ((1 : (RatFunc F)ˣ) ^ (χ i j))) := by
      ext i
      have h1 : (∏ j : Fin r, (u ^ (v j)) ^ (χ i j)) = u ^ (∑ j : Fin r, v j * χ i j) := by
        simp_rw [← zpow_mul]
        clear hv
        induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
      have hsum0 : (∑ j : Fin r, v j * χ i j) = 0 := by
        simpa [mul_comm] using hv i
      dsimp [t]
      rw [h1, hsum0, zpow_zero]
      simp
    have ht1 : t = fun _ => 1 := hinj (RatFunc F) hprod
    ext j
    change v j = 0
    have huj : u ^ (v j) = 1 := congrFun ht1 j
    have hval : (RatFunc.X : RatFunc F) ^ (v j) = 1 := by
      simpa [u] using congrArg Units.val huj
    by_contra hvj
    rcases lt_or_gt_of_ne hvj with hneg | hpos
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, v j = -(m : ℤ) ∧ 1 ≤ m :=
        ⟨(-v j).toNat, by omega, by omega⟩
      rw [hm.1, zpow_neg, zpow_natCast, inv_eq_one] at hval
      have hdeg := congrArg (fun q : RatFunc F => q) hval
      have hpoly : (Polynomial.X : F[X]) ^ m = 1 := by
        apply RatFunc.algebraMap_injective F
        simpa [map_pow, RatFunc.algebraMap_X] using hval
      have hnd := congrArg Polynomial.natDegree hpoly
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hnd
      omega
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, v j = (m : ℤ) ∧ 1 ≤ m :=
        ⟨(v j).toNat, by omega, by omega⟩
      rw [hm.1, zpow_natCast] at hval
      have hpoly : (Polynomial.X : F[X]) ^ m = 1 := by
        apply RatFunc.algebraMap_injective F
        simpa [map_pow, RatFunc.algebraMap_X] using hval
      have hnd := congrArg Polynomial.natDegree hpoly
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hnd
      omega
  let LQ : Submodule ℚ (Fin r → ℚ) :=
    Submodule.span ℚ (Set.range fun i : Fin n => fun j : Fin r => (χ i j : ℚ))
  have hLQ : LQ = ⊤ := by
    by_contra hne
    let Qmod := (Fin r → ℚ) ⧸ LQ
    have hnt : Nontrivial Qmod := Submodule.Quotient.nontrivial_iff.mpr hne
    obtain ⟨q, hq⟩ := exists_ne (0 : Qmod)
    let B := Module.Basis.ofVectorSpace ℚ Qmod
    have hB : ∃ idx, B.repr q idx ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hq
      apply B.repr.injective
      ext idx
      simp [hall idx]
    obtain ⟨idx, hidx⟩ := hB
    let φ : (Fin r → ℚ) →ₗ[ℚ] ℚ := ((Finsupp.lapply idx).comp B.repr.toLinearMap).comp LQ.mkQ
    have hφ_ne : ∃ j : Fin r, φ (Pi.single j 1) ≠ 0 := by
      by_contra hall
      push_neg at hall
      obtain ⟨x, rfl⟩ := LQ.mkQ_surjective q
      have hx : x = ∑ j : Fin r, x j • Pi.single j (1 : ℚ) := by
        ext j
        simp [Pi.single_apply]
      have hφx : φ x = 0 := by
        rw [hx, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_smul, hall j, smul_zero]
      exact hidx hφx
    let D : ℕ := ∏ j : Fin r, (φ (Pi.single j 1)).den
    have hD_pos : 0 < D := Finset.prod_pos fun j _ => (φ (Pi.single j 1)).pos
    let wQ : Fin r → ℚ := fun j => (D : ℚ) * φ (Pi.single j 1)
    have hwQ_int : ∀ j : Fin r, ∃ z : ℤ, (z : ℚ) = wQ j := by
      intro j
      have hdvd : (φ (Pi.single j 1)).den ∣ D :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨(φ (Pi.single j 1)).num * (k : ℤ), ?_⟩
      dsimp [wQ]
      have hmul := Rat.mul_den_eq_num (φ (Pi.single j 1))
      rw [hk]
      push_cast
      nlinarith
    choose v hv using hwQ_int
    have hv0 : v = 0 := by
      apply hQ_ortho_zero v
      intro i
      have hq0 : ((∑ j : Fin r, χ i j * v j : ℤ) : ℚ) = 0 := by
        push_cast
        simp_rw [hv]
        dsimp [wQ]
        simp_rw [← mul_assoc, mul_comm (χ i _ : ℚ) (D : ℚ), mul_assoc]
        rw [← Finset.mul_sum]
        have hlin : (∑ j : Fin r, (χ i j : ℚ) * φ (Pi.single j 1)) =
            φ (fun j => (χ i j : ℚ)) := by
          have hvec : (fun j : Fin r => (χ i j : ℚ)) =
              ∑ j : Fin r, (χ i j : ℚ) • Pi.single j (1 : ℚ) := by
            ext j; simp [Pi.single_apply]
          conv_rhs => rw [hvec, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_eq_mul]
        rw [hlin]
        have hmem : (fun j : Fin r => (χ i j : ℚ)) ∈ LQ :=
          Submodule.subset_span ⟨i, rfl⟩
        have hker : φ (fun j : Fin r => (χ i j : ℚ)) = 0 := by
          have hq0 : LQ.mkQ (fun j : Fin r => (χ i j : ℚ)) = 0 := by
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero LQ).mpr hmem]
          dsimp [φ]
          rw [hq0, map_zero]
          rfl
        rw [hker, mul_zero]
      exact_mod_cast hq0
    obtain ⟨j₀, hj₀⟩ := hφ_ne
    have hvj : (v j₀ : ℚ) = 0 := by rw [hv0]; simp
    rw [hv j₀] at hvj
    dsimp [wQ] at hvj
    have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    exact hj₀ ((mul_eq_zero.mp hvj).resolve_left hD0)
  -- Clear denominators from LQ = ⊤ to find m₀ ≥ 1 with m₀ • x ∈ L for all x : Fin r → ℤ
  have hex_mult : ∃ m : ℕ, 1 ≤ m ∧ ∀ x : Fin r → ℤ, (m : ℤ) • x ∈ L := by
    have hbasis : ∀ j : Fin r, ∃ d : ℕ, 1 ≤ d ∧ (d : ℤ) • (Pi.single j (1 : ℤ) : Fin r → ℤ) ∈ L := by
      intro j
      have hmem : (Pi.single j (1 : ℚ) : Fin r → ℚ) ∈ LQ := by rw [hLQ]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      let D : ℕ := ∏ i : Fin n, (c i).den
      have hD : 1 ≤ D := Nat.succ_le_of_lt (Finset.prod_pos fun i _ => (c i).pos)
      have hci_int : ∀ i : Fin n, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * c i := by
        intro i
        obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun u : Fin n => (c u).den) (Finset.mem_univ i)
        refine ⟨(c i).num * (k : ℤ), ?_⟩
        have hmul := Rat.mul_den_eq_num (c i)
        dsimp [D]
        rw [hk]
        push_cast
        nlinarith
      choose z hz using hci_int
      refine ⟨D, hD, ?_⟩
      have heq_vec : (D : ℤ) • (Pi.single j (1 : ℤ) : Fin r → ℤ) = ∑ i : Fin n, z i • χ i := by
        ext l
        have hq : (((D : ℤ) • (Pi.single j (1 : ℤ) : Fin r → ℤ)) l : ℚ) =
            ((∑ i : Fin n, z i • χ i) l : ℚ) := by
          have hlhs := congrArg (fun f : Fin r → ℚ => (D : ℚ) * f l) hc
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hlhs
          rw [Finset.mul_sum] at hlhs
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
          calc ((D : ℤ) * (Pi.single j (1 : ℤ) : Fin r → ℤ) l : ℚ)
              = (D : ℚ) * (Pi.single j (1 : ℚ) : Fin r → ℚ) l := by
                by_cases hlj : l = j <;> simp [hlj]
            _ = ∑ i : Fin n, ((D : ℚ) * c i) * (χ i l : ℚ) := by
                rw [← hlhs]
                refine Finset.sum_congr rfl fun i _ => by ring
            _ = ∑ i : Fin n, (z i : ℚ) * (χ i l : ℚ) := by
                refine Finset.sum_congr rfl fun i _ => by rw [hz i]
        exact_mod_cast hq
      rw [heq_vec]
      exact Submodule.sum_mem L fun i _ => Submodule.smul_mem L (z i) (Submodule.subset_span ⟨i, rfl⟩)
    choose d hd1 hdL using hbasis
    refine ⟨∏ j : Fin r, d j, Nat.succ_le_of_lt (Finset.prod_pos fun j _ => hd1 j), ?_⟩
    intro x
    have hx : x = ∑ j : Fin r, x j • Pi.single j (1 : ℤ) := by
      ext j; simp [Pi.single_apply]
    rw [hx, Finset.smul_sum]
    refine Submodule.sum_mem L fun j _ => ?_
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ j)
    have hrew : ((∏ u : Fin r, d u : ℕ) : ℤ) • (x j • (Pi.single j (1 : ℤ) : Fin r → ℤ)) =
        ((k : ℤ) * x j) • ((d j : ℤ) • (Pi.single j (1 : ℤ) : Fin r → ℤ)) := by
      ext l
      rw [hk]
      push_cast
      simp [smul_eq_mul]
      ring
    rw [hrew]
    exact Submodule.smul_mem L _ (hdL j)
  obtain ⟨m₀, hm₀1, hm₀L⟩ := hex_mult
  by_contra hL_ne
  have hprod_closed : ∀ a b : ℕ,
      (∀ x : Fin r → ℤ, ∃ y ∈ L, ∃ z : Fin r → ℤ, x = y + (a : ℤ) • z) →
      (∀ x : Fin r → ℤ, ∃ y ∈ L, ∃ z : Fin r → ℤ, x = y + (b : ℤ) • z) →
      (∀ x : Fin r → ℤ, ∃ y ∈ L, ∃ z : Fin r → ℤ, x = y + ((a * b : ℕ) : ℤ) • z) := by
    intro a b ha hb x
    obtain ⟨y₁, hy₁, z₁, rfl⟩ := ha x
    obtain ⟨y₂, hy₂, z₂, rfl⟩ := hb z₁
    refine ⟨y₁ + (a : ℤ) • y₂, L.add_mem hy₁ (L.smul_mem (a : ℤ) hy₂), z₂, ?_⟩
    ext j
    push_cast
    simp [smul_eq_mul]
    ring
  have hex_prime : ∃ p : ℕ, p.Prime ∧ ¬ (∀ x : Fin r → ℤ, ∃ y ∈ L, ∃ z : Fin r → ℤ, x = y + (p : ℤ) • z) := by
    by_contra hall_primes
    push_neg at hall_primes
    have hall_nat : ∀ m : ℕ, 1 ≤ m → ∀ x : Fin r → ℤ, ∃ y ∈ L, ∃ z : Fin r → ℤ, x = y + (m : ℤ) • z := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm1
        by_cases hm_eq : m = 1
        · subst hm_eq
          intro x
          exact ⟨0, L.zero_mem, x, by simp⟩
        · have hm2 : 2 ≤ m := by omega
          let p := m.minFac
          have hp : p.Prime := Nat.minFac_prime (by omega)
          have hdvd : p ∣ m := Nat.minFac_dvd m
          obtain ⟨k, hk⟩ := hdvd
          have hk1 : 1 ≤ k := by
            rcases Nat.eq_zero_or_pos k with rfl | hpos
            · simp at hk; omega
            · exact hpos
          have hkm : k < m := by
            have hp2 : 2 ≤ p := hp.two_le
            nlinarith
          have ihk := ih k hkm hk1
          have hpk := hprod_closed p k (hall_primes p hp) ihk
          simpa [← hk] using hpk
    apply hL_ne
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy, z, rfl⟩ := hall_nat m₀ hm₀1 x
    exact L.add_mem hy (hm₀L z)
  obtain ⟨p, hp, hnot_p⟩ := hex_prime
  haveI : Fact p.Prime := ⟨hp⟩
  let modP : (Fin r → ℤ) → (Fin r → ZMod p) := fun x j => (x j : ZMod p)
  let Lp : Submodule (ZMod p) (Fin r → ZMod p) :=
    Submodule.span (ZMod p) (Set.range fun i : Fin n => modP (χ i))
  have hLp_ne : Lp ≠ ⊤ := by
    intro htop
    apply hnot_p
    intro x
    have hmem : modP x ∈ Lp := by rw [htop]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    let y : Fin r → ℤ := ∑ i : Fin n, ((c i).val : ℤ) • χ i
    have hyL : y ∈ L := Submodule.sum_mem L fun i _ =>
      Submodule.smul_mem L _ (Submodule.subset_span ⟨i, rfl⟩)
    have hdiv : ∀ j : Fin r, (p : ℤ) ∣ (x j - y j) := by
      intro j
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hcj := congrFun hc j
      simp only [modP, y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcj ⊢
      push_cast
      simp only [ZMod.natCast_zmod_val]
      rw [hcj, sub_self]
    choose z hz using hdiv
    refine ⟨y, hyL, z, ?_⟩
    ext j
    have := hz j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  let Qp := (Fin r → ZMod p) ⧸ Lp
  have hntp : Nontrivial Qp := Submodule.Quotient.nontrivial_iff.mpr hLp_ne
  obtain ⟨qp, hqp⟩ := exists_ne (0 : Qp)
  let Bp := Module.Basis.ofVectorSpace (ZMod p) Qp
  have hBp : ∃ idx, Bp.repr qp idx ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hqp
    apply Bp.repr.injective
    ext idx
    simp [hall idx]
  obtain ⟨idx, hidx⟩ := hBp
  let φp : (Fin r → ZMod p) →ₗ[ZMod p] ZMod p :=
    ((Finsupp.lapply idx).comp Bp.repr.toLinearMap).comp Lp.mkQ
  have hφp_ne : ∃ j : Fin r, φp (Pi.single j 1) ≠ 0 := by
    by_contra hall
    push_neg at hall
    obtain ⟨x, rfl⟩ := Lp.mkQ_surjective qp
    have hx : x = ∑ j : Fin r, x j • Pi.single j (1 : ZMod p) := by ext j; simp [Pi.single_apply]
    have h0 : φp x = 0 := by
      rw [hx, map_sum]
      refine Finset.sum_eq_zero fun j _ => by rw [map_smul, hall j, smul_zero]
    exact hidx h0
  obtain ⟨j₀, hj₀⟩ := hφp_ne
  let c : Fin r → ℕ := fun j => (φp (Pi.single j 1)).val
  have hc_lt : ∀ j, c j < p := fun j => (φp (Pi.single j 1)).val_lt
  have hcj₀_pos : 0 < c j₀ := by
    by_contra h0
    have hc0 : c j₀ = 0 := by omega
    apply hj₀
    have := ZMod.natCast_zmod_val (φp (Pi.single j₀ 1))
    dsimp [c] at hc0
    rw [hc0, Nat.cast_zero] at this
    exact this.symm
  have hdvd_chi : ∀ i : Fin n, (p : ℤ) ∣ ∑ j : Fin r, χ i j * (c j : ℤ) := by
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hlin : (∑ j : Fin r, (χ i j : ZMod p) * (c j : ZMod p)) = φp (modP (χ i)) := by
      have hvec : modP (χ i) = ∑ j : Fin r, (χ i j : ZMod p) • Pi.single j (1 : ZMod p) := by
        ext j; simp [modP, Pi.single_apply]
      conv_rhs => rw [hvec, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]
      dsimp [c]
      rw [ZMod.natCast_zmod_val]
    rw [hlin]
    have hmem : modP (χ i) ∈ Lp := Submodule.subset_span ⟨i, rfl⟩
    have hq0 : Lp.mkQ (modP (χ i)) = 0 := by
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Lp).mpr hmem]
    dsimp [φp]
    rw [hq0, map_zero]
    rfl
  by_cases hpF : (p : F) = 0
  · -- Characteristic p: use DualNumber F = TrivSqZeroExt F F
    let du : F → (TrivSqZeroExt F F)ˣ := fun a =>
      { val := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr a
        inv := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-a)
        val_inv := by ext <;> simp
        inv_val := by ext <;> simp }
    have hdu_one : du 0 = 1 := by
      apply Units.ext; ext <;> simp [du]
    have hdu_mul : ∀ a b : F, du (a + b) = du a * du b := by
      intro a b; apply Units.ext; ext <;> simp [du, add_comm]
    have hdu_zpow : ∀ (a : F) (m : ℤ), (du a) ^ m = du ((m : F) * a) := by
      intro a m
      let hom : Multiplicative F →* (TrivSqZeroExt F F)ˣ :=
        { toFun := fun x => du (Multiplicative.toAdd x)
          map_one' := hdu_one
          map_mul' := fun x y => hdu_mul _ _ }
      change hom (Multiplicative.ofAdd a) ^ m = hom (Multiplicative.ofAdd ((m : F) * a))
      rw [← map_zpow]
      congr 1
      change Multiplicative.ofAdd (m • a) = Multiplicative.ofAdd ((m : F) * a)
      rw [zsmul_eq_mul]
    let t : Fin r → (TrivSqZeroExt F F)ˣ := fun j => du (c j : F)
    have hprod : (fun i : Fin n => ∏ j : Fin r, (t j) ^ (χ i j)) =
        (fun i : Fin n => ∏ j : Fin r, ((1 : (TrivSqZeroExt F F)ˣ) ^ (χ i j))) := by
      funext i
      have h1 : (∏ j : Fin r, (du (c j : F)) ^ (χ i j)) =
          du (∑ j : Fin r, (χ i j : F) * (c j : F)) := by
        simp_rw [hdu_zpow]
        induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
        | empty => simpa using hdu_one.symm
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, hdu_mul, ih]
      dsimp [t]
      rw [h1]
      obtain ⟨k, hk⟩ := hdvd_chi i
      have hzero : (∑ j : Fin r, (χ i j : F) * (c j : F)) = 0 := by
        have hcast : ((∑ j : Fin r, χ i j * (c j : ℤ) : ℤ) : F) = (p : F) * (k : F) := by
          rw [hk]; push_cast; ring
        rw [hpF, zero_mul] at hcast
        simpa using hcast
      rw [hzero, hdu_one]
      simp only [one_zpow, Finset.prod_const_one]
    have ht1 : t = fun _ => 1 := hinj (TrivSqZeroExt F F) hprod
    have hcj0 : (c j₀ : F) = 0 := by
      simpa [t, du] using
        congrArg (fun u : (TrivSqZeroExt F F)ˣ => (u : (TrivSqZeroExt F F)).snd) (congrFun ht1 j₀)
    have hcop : Nat.Coprime (c j₀) p :=
      (hp.coprime_iff_not_dvd.mpr fun hdvd =>
        Nat.not_le_of_lt (hc_lt j₀) (Nat.le_of_dvd hcj₀_pos hdvd)).symm
    have hbez := Nat.gcd_eq_gcd_ab (c j₀) p
    rw [hcop.gcd_eq_one] at hbez
    have h1F : (1 : F) = 0 := by
      have hbezZ : (1 : ℤ) = (c j₀ : ℤ) * Nat.gcdA (c j₀) p + (p : ℤ) * Nat.gcdB (c j₀) p := by
        exact_mod_cast hbez
      have hcast := congrArg (Int.cast : ℤ → F) hbezZ
      push_cast at hcast
      simpa [hcj0, hpF] using hcast
    exact one_ne_zero h1F
  · -- Characteristic ≠ p: use A = AlgebraicClosure F
    let Kbar := AlgebraicClosure F
    have hpK : (p : Kbar) ≠ 0 := by
      intro h0
      apply hpF
      exact (algebraMap F Kbar).injective (by simpa using h0)
    have hex_zeta : ∃ ζ : Kbar, ζ ^ p = 1 ∧ ζ ≠ 1 := by
      by_contra hno
      push_neg at hno
      let P : Kbar[X] := Polynomial.X ^ p - 1
      have hdegP : P.natDegree = p := by
        simpa [P] using (Polynomial.natDegree_X_pow_sub_C (n := p) (a := (1 : Kbar)))
      have hmonP : P.Monic := Polynomial.monic_X_pow_sub_C 1 hp.ne_zero
      have hsp : P.Splits := IsAlgClosed.splits P
      have hcard : P.roots.card = p := by
        rw [Polynomial.Splits.natDegree_eq_card_roots hsp] at hdegP
        exact hdegP
      have hall1 : ∀ r ∈ P.roots, r = (1 : Kbar) := by
        intro x hx
        have hroot : P.IsRoot x := (Polynomial.mem_roots hmonP.ne_zero).mp hx
        have hxp : x ^ p = 1 := sub_eq_zero.mp (by simpa [P] using hroot)
        exact hno x hxp
      have hroots_eq : P.roots = Multiset.replicate p (1 : Kbar) := by
        rw [Multiset.eq_replicate]
        exact ⟨hcard, hall1⟩
      have hP_eq : P = (Polynomial.X - 1) ^ p := by
        have hprod := Polynomial.Splits.eq_prod_roots_of_monic hsp hmonP
        rw [hroots_eq] at hprod
        simpa [Multiset.map_replicate] using hprod
      have hderiv := congrArg (fun q : Kbar[X] => Polynomial.eval 1 (Polynomial.derivative q)) hP_eq
      have hp2 : 2 ≤ p := hp.two_le
      have hlhs : Polynomial.eval 1 (Polynomial.derivative P) = (p : Kbar) := by
        dsimp [P]
        rw [derivative_sub, derivative_one, sub_zero, derivative_X_pow]
        simp
      have hrhs : Polynomial.eval 1 (Polynomial.derivative ((Polynomial.X - 1 : Kbar[X]) ^ p)) = 0 := by
        have hd := derivative_pow (Polynomial.X - 1 : Kbar[X]) p
        rw [derivative_sub, derivative_X, derivative_one, sub_zero, mul_one] at hd
        rw [hd]
        simp [zero_pow (by omega : p - 1 ≠ 0)]
      rw [hlhs, hrhs] at hderiv
      exact hpK hderiv
    obtain ⟨ζ, hζp, hζ1⟩ := hex_zeta
    have hζ0 : ζ ≠ 0 := by
      intro h0
      rw [h0, zero_pow hp.ne_zero] at hζp
      exact zero_ne_one hζp
    let uζ : Kbarˣ := Units.mk0 ζ hζ0
    have huζp : uζ ^ p = 1 := by
      apply Units.ext
      simpa [uζ] using hζp
    have huζ_zpow_p : uζ ^ (p : ℤ) = 1 := by simpa using huζp
    let t : Fin r → Kbarˣ := fun j => uζ ^ (c j : ℤ)
    have hprod : (fun i : Fin n => ∏ j : Fin r, (t j) ^ (χ i j)) =
        (fun i : Fin n => ∏ j : Fin r, ((1 : Kbarˣ) ^ (χ i j))) := by
      ext i
      have h1 : (∏ j : Fin r, (uζ ^ (c j : ℤ)) ^ (χ i j)) =
          uζ ^ (∑ j : Fin r, (c j : ℤ) * χ i j) := by
        simp_rw [← zpow_mul]
        induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
      dsimp [t]
      rw [h1]
      obtain ⟨k, hk⟩ := hdvd_chi i
      have hsum : (∑ j : Fin r, (c j : ℤ) * χ i j) = (p : ℤ) * k := by
        simpa [mul_comm] using hk
      rw [hsum, zpow_mul, huζ_zpow_p, one_zpow]
      simp
    have ht1 : t = fun _ => 1 := hinj Kbar hprod
    have huc : uζ ^ (c j₀ : ℤ) = 1 := congrFun ht1 j₀
    have hcop : Nat.Coprime (c j₀) p :=
      (hp.coprime_iff_not_dvd.mpr fun hdvd =>
        Nat.not_le_of_lt (hc_lt j₀) (Nat.le_of_dvd hcj₀_pos hdvd)).symm
    have hbez := Nat.gcd_eq_gcd_ab (c j₀) p
    rw [hcop.gcd_eq_one] at hbez
    have hbezZ : (1 : ℤ) = (c j₀ : ℤ) * Nat.gcdA (c j₀) p + (p : ℤ) * Nat.gcdB (c j₀) p := by
      exact_mod_cast hbez
    have hu1 : uζ = 1 := by
      calc uζ = uζ ^ (1 : ℤ) := (zpow_one uζ).symm
        _ = uζ ^ ((c j₀ : ℤ) * Nat.gcdA (c j₀) p + (p : ℤ) * Nat.gcdB (c j₀) p) := by rw [← hbezZ]
        _ = (uζ ^ (c j₀ : ℤ)) ^ Nat.gcdA (c j₀) p * (uζ ^ (p : ℤ)) ^ Nat.gcdB (c j₀) p := by
            rw [zpow_add, zpow_mul, zpow_mul]
        _ = 1 := by rw [huc, huζ_zpow_p, one_zpow, one_zpow, mul_one]
    exact hζ1 (congrArg Units.val hu1)

section UltrametricMinors

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]

private lemma ultrametric_sum_norm_le {ι : Type*} (s : Finset ι) (f : ι → F) {B : ℝ}
    (hB0 : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max (f a) (∑ i ∈ s, f i)).trans ?_
    exact max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma ultrametric_det_norm_le {m : ℕ} (Z : Matrix (Fin m) (Fin m) F) {B : ℝ}
    (hB0 : 0 ≤ B) (hZ : ∀ a b : Fin m, ‖Z a b‖ ≤ B) :
    ‖Z.det‖ ≤ B ^ m := by
  rw [Matrix.det_apply]
  refine ultrametric_sum_norm_le Finset.univ _ (pow_nonneg hB0 m) fun τ _ => ?_
  have hsign : ‖(Equiv.Perm.sign τ • (∏ a : Fin m, Z (τ a) a) : F)‖ =
      ‖∏ a : Fin m, Z (τ a) a‖ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  rw [hsign, norm_prod]
  calc (∏ a : Fin m, ‖Z (τ a) a‖) ≤ ∏ _a : Fin m, B := by
        gcongr
        exact hZ (τ _) _
    _ = B ^ m := by simp

private lemma prefix_sum_le_inj_sum {n m : ℕ} (hm : m ≤ n) {g : Fin n → ℤ} (hg : Monotone g)
    {h : Fin m → Fin n} (hh : Function.Injective h) :
    (∑ a : Fin m, g ⟨a.val, Nat.lt_of_lt_of_le a.isLt hm⟩) ≤ ∑ a : Fin m, g (h a) := by
  classical
  let S : Finset (Fin n) := Finset.univ.image h
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injective _ hh, Finset.card_fin]
  have hsumS : (∑ a : Fin m, g (h a)) = ∑ x ∈ S, g x :=
    (Finset.sum_image fun _ _ _ _ heq => hh heq).symm
  rw [hsumS]
  let emb : Fin m ↪o Fin n := S.orderEmbOfFin hcard
  have hsum_emb : (∑ x ∈ S, g x) = ∑ a : Fin m, g (emb a) := by
    rw [← Finset.sum_coe_sort S]
    let eS : Fin m ≃ ↥S := (Finset.orderIsoOfFin S hcard).toEquiv
    rw [← Equiv.sum_comp eS (fun x : ↥S => g x.1)]
    rfl
  rw [hsum_emb]
  have hval_le : ∀ k : ℕ, ∀ (hk : k < m), k ≤ (emb ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k < m := Nat.lt_of_succ_lt hk
      have hlt : emb ⟨k, hk'⟩ < emb ⟨k + 1, hk⟩ :=
        emb.strictMono (show (⟨k, hk'⟩ : Fin m) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk') hlt)
  refine Finset.sum_le_sum fun a _ => hg ?_
  exact hval_le a.val a.isLt

private lemma diag_sandwich_prefix_bound {n : ℕ} {π : F} (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    {d₁ d₂ : Fin n → ℤ} {X Y : Matrix (Fin n) (Fin n) F} {B : ℝ} (hB1 : 1 ≤ B)
    (hX : ∀ i j, ‖X i j‖ ≤ B) (hY : ∀ i j, ‖Y i j‖ ≤ B)
    (heq : Matrix.diagonal (fun u => π ^ d₁ u) = X * Matrix.diagonal (fun u => π ^ d₂ u) * Y)
    (m : ℕ) (hm : m ≤ n) :
    let p₁ := Tuple.sort d₁
    let p₂ := Tuple.sort d₂
    ((∑ a : Fin m, d₂ (p₂ ⟨a.val, Nat.lt_of_lt_of_le a.isLt hm⟩) : ℤ) : ℝ) -
      ((∑ a : Fin m, d₁ (p₁ ⟨a.val, Nat.lt_of_lt_of_le a.isLt hm⟩) : ℤ) : ℝ) ≤
      (2 * (n : ℝ) * Real.log B) / (-Real.log ‖π‖) := by
  classical
  intro p₁ p₂
  have hB0 : 0 ≤ B := by linarith
  let f : Fin m → Fin n := fun a => p₁ ⟨a.val, Nat.lt_of_lt_of_le a.isLt hm⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have h1 := p₁.injective hab
    exact Fin.ext (Fin.mk.inj h1)
  let Z : Matrix (Fin m) (Fin m) F := (Matrix.diagonal (fun u => π ^ d₁ u)).submatrix f f
  have hZ_diag : Z = Matrix.diagonal (fun a : Fin m => π ^ d₁ (f a)) := by
    ext a b
    dsimp [Z]
    by_cases hab : a = b
    · subst hab; simp
    · have hfab : f a ≠ f b := fun h => hab (hf_inj h)
      simp [Matrix.diagonal_apply, hab, hfab]
  have hdet_lhs : ‖Z.det‖ = ‖π‖ ^ (∑ a : Fin m, d₁ (f a)) := by
    rw [hZ_diag, Matrix.det_diagonal, norm_prod]
    simp_rw [norm_zpow]
    clear Z hZ_diag
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hπ0.ne', ih]
  have hZ_rhs : Z = fun a : Fin m => ∑ u : Fin n, (X (f a) u * π ^ d₂ u) • (fun b : Fin m => Y u (f b)) := by
    ext a b
    dsimp [Z]
    rw [heq]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Finset.sum_mul]
  have hdet_expand : Z.det = ∑ h : Fin m → Fin n,
      (∏ a : Fin m, (X (f a) (h a) * π ^ d₂ (h a))) *
        Matrix.det (Matrix.of fun a b : Fin m => Y (h a) (f b)) := by
    let ML := (Matrix.detRowAlternating (R := F) (n := Fin m)).toMultilinearMap
    have hZ_rows : (fun a b : Fin m => Z a b) =
        fun a : Fin m => ∑ u : Fin n, (X (f a) u * π ^ d₂ u) • (fun b : Fin m => Y u (f b)) := by
      ext a b
      simpa using congrFun (congrFun hZ_rhs a) b
    calc Z.det = ML (fun a b : Fin m => Z a b) := rfl
      _ = ML (fun a : Fin m => ∑ u : Fin n, (X (f a) u * π ^ d₂ u) • (fun b : Fin m => Y u (f b))) := by
          rw [hZ_rows]
      _ = ∑ h : Fin m → Fin n, ML (fun a : Fin m => (X (f a) (h a) * π ^ d₂ (h a)) • (fun b : Fin m => Y (h a) (f b))) :=
          ML.map_sum (fun a u => (X (f a) u * π ^ d₂ u) • (fun b : Fin m => Y u (f b)))
      _ = _ := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [ML.map_smul_univ]
          rfl
  let S₂ : ℤ := ∑ a : Fin m, d₂ (p₂ ⟨a.val, Nat.lt_of_lt_of_le a.isLt hm⟩)
  have hdet_ub : ‖Z.det‖ ≤ B ^ (2 * m) * ‖π‖ ^ S₂ := by
    rw [hdet_expand]
    refine ultrametric_sum_norm_le Finset.univ _
      (mul_nonneg (pow_nonneg hB0 _) (zpow_nonneg hπ0.le _)) fun h _ => ?_
    by_cases hh : Function.Injective h
    · rw [norm_mul, norm_prod]
      have hprod_split : (∏ a : Fin m, ‖X (f a) (h a) * π ^ d₂ (h a)‖) =
          (∏ a : Fin m, ‖X (f a) (h a)‖) * (∏ a : Fin m, ‖π‖ ^ d₂ (h a)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a _ => by rw [norm_mul, norm_zpow]
      rw [hprod_split]
      have hX_ub : (∏ a : Fin m, ‖X (f a) (h a)‖) ≤ B ^ m := by
        calc (∏ a : Fin m, ‖X (f a) (h a)‖) ≤ ∏ _a : Fin m, B := by
              gcongr
              exact hX _ _
          _ = B ^ m := by simp
      have hY_ub : ‖Matrix.det (Matrix.of fun a b : Fin m => Y (h a) (f b))‖ ≤ B ^ m :=
        ultrametric_det_norm_le _ hB0 (fun a b => hY (h a) (f b))
      have hπ_prod : (∏ a : Fin m, ‖π‖ ^ d₂ (h a)) = ‖π‖ ^ (∑ a : Fin m, d₂ (h a)) := by
        induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hπ0.ne', ih]
      rw [hπ_prod]
      have hexp_le : S₂ ≤ ∑ a : Fin m, d₂ (h a) := by
        have hstep := prefix_sum_le_inj_sum hm (Tuple.monotone_sort d₂) (p₂.symm.injective.comp hh)
        dsimp [S₂, p₂, Function.comp] at hstep ⊢
        simpa only [Equiv.apply_symm_apply] using hstep
      have hπ_ub : ‖π‖ ^ (∑ a : Fin m, d₂ (h a)) ≤ ‖π‖ ^ S₂ :=
        zpow_le_zpow_right_of_le_one₀ hπ0 hπ1.le hexp_le
      calc (∏ a : Fin m, ‖X (f a) (h a)‖) * ‖π‖ ^ (∑ a : Fin m, d₂ (h a)) *
            ‖Matrix.det (Matrix.of fun a b : Fin m => Y (h a) (f b))‖
          = ((∏ a : Fin m, ‖X (f a) (h a)‖) * ‖Matrix.det (Matrix.of fun a b : Fin m => Y (h a) (f b))‖) *
              ‖π‖ ^ (∑ a : Fin m, d₂ (h a)) := by ring
        _ ≤ (B ^ m * B ^ m) * ‖π‖ ^ S₂ := by
            refine mul_le_mul (mul_le_mul hX_ub hY_ub (norm_nonneg _) (pow_nonneg hB0 m))
              hπ_ub (zpow_nonneg hπ0.le _) (mul_nonneg (pow_nonneg hB0 m) (pow_nonneg hB0 m))
        _ = B ^ (2 * m) * ‖π‖ ^ S₂ := by rw [← pow_add, two_mul]
    · simp only [Function.Injective, not_forall] at hh
      obtain ⟨a₁, a₂, heqh, hne⟩ := hh
      have hdet0 : Matrix.det (Matrix.of fun a b : Fin m => Y (h a) (f b)) = 0 :=
        Matrix.det_zero_of_row_eq hne (by ext b; simp [heqh])
      rw [hdet0, mul_zero, norm_zero]
      exact mul_nonneg (pow_nonneg hB0 _) (zpow_nonneg hπ0.le _)
  rw [hdet_lhs] at hdet_ub
  have hBm_le : B ^ (2 * m) ≤ B ^ (2 * n) :=
    pow_le_pow_right₀ hB1 (Nat.mul_le_mul_left 2 hm)
  have hineq : ‖π‖ ^ (∑ a : Fin m, d₁ (f a)) ≤ B ^ (2 * n) * ‖π‖ ^ S₂ :=
    hdet_ub.trans (mul_le_mul_of_nonneg_right hBm_le (zpow_nonneg hπ0.le _))
  have hlog_le := Real.log_le_log (zpow_pos hπ0 _) hineq
  rw [Real.log_mul (pow_pos (by linarith) _).ne' (zpow_pos hπ0 _).ne',
    Real.log_pow, Real.log_zpow, Real.log_zpow] at hlog_le
  have hlogπ_neg : Real.log ‖π‖ < 0 := Real.log_neg hπ0 hπ1
  have hneg_pos : 0 < -Real.log ‖π‖ := neg_pos.mpr hlogπ_neg
  rw [le_div_iff₀ hneg_pos]
  dsimp [f, S₂] at hlog_le
  push_cast at hlog_le ⊢
  linarith

end UltrametricMinors

end Part2

theorem hc_cocharacter_filtrations_apartment.{u₁, u₂, u₄} : (by
  classical
  exact ((∀ (F : Type u₁) [NontriviallyNormedField F] (n : ℕ),
 let M := Matrix (Fin n) (Fin n) F
 let co := fun (A : Mˣ) (w : Fin n → ℤ) (s : F) =>
   (A : M) * Matrix.diagonal (fun i => s ^ w i) * (↑A⁻¹ : M)
 let fil := fun (A : Mˣ) (w : Fin n → ℤ) (k : ℤ) =>
   Submodule.span F {x : Fin n → F | ∃ i, k ≤ w i ∧ x = fun j => (A : M) j i}
 ∀ (G : Subgroup Mˣ), IsClosed (G : Set Mˣ) →
 ∀ (A B : Mˣ) (w z : Fin n → ℤ),
 (∀ s : F, s ≠ 0 → ∃ g ∈ G, (g : M) = co A w s) →
 (∀ s : F, s ≠ 0 → ∃ g ∈ G, (g : M) = co B z s) →
 (∀ g ∈ G,
   (∀ k x, x ∈ fil A w k → (g : M).mulVec x ∈ fil A w k) ↔
   ∃ h ∈ G, Filter.Tendsto (fun s : F => co A w s * (g : M) * co A w s⁻¹)
     (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds (h : M))) ∧
 ((∀ k, fil A w k = fil B z k) →
   ∃ h ∈ G,
     Filter.Tendsto (fun s : F => co A w s * co B z s⁻¹)
       (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds (h : M)) ∧
     Filter.Tendsto (fun s : F => co A w s * (h : M) * co A w s⁻¹)
       (nhdsWithin 0 ({0}ᶜ : Set F)) (nhds (1 : M)) ∧
     ∀ s : F, (h : M) * co B z s * (↑h⁻¹ : M) = co A w s)) ∧
(∀ (F : Type u₂) [NontriviallyNormedField F] [IsUltrametricDist F]
 (r n : ℕ) (χ : Fin n → Fin r → ℤ),
 (∀ (A : Type u₂) [CommRing A] [Algebra F A],
   Function.Injective (fun t : Fin r → Aˣ => fun i : Fin n => ∏ j, (t j) ^ (χ i j))) →
 Submodule.span ℤ (Set.range χ) = ⊤ ∧
 ∀ (π : F), 0 < ‖π‖ → ‖π‖ < 1 →
 let M := Matrix (Fin n) (Fin n) F
 let co := fun (A : Mˣ) (w : Fin n → ℤ) (s : F) =>
   (A : M) * Matrix.diagonal (fun i => s ^ w i) * (↑A⁻¹ : M)
 let fil := fun (A : Mˣ) (w : Fin n → ℤ) (k : ℤ) =>
   Submodule.span F {x : Fin n → F | ∃ i, k ≤ w i ∧ x = fun j => (A : M) j i}
 ∀ (A : Mˣ) (w : Fin n → ℤ) (K : Set Mˣ), IsCompact K →
 ∀ (left right : ℕ → Mˣ) (lam : ℕ → Fin r → ℤ),
 (∀ k, 0 < k → left k ∈ K ∧ right k ∈ K ∧
   co A w (π ^ (-(k : ℤ))) = (left k : M) *
     Matrix.diagonal (fun i => π ^ (∑ j, χ i j * lam k j)) * (right k : M)) →
 (∃ C : ℝ, 0 ≤ C ∧ ∀ k, 0 < k → ∀ j,
   |(lam k j : ℝ) / (k : ℝ)| ≤ C) ∧
 ∃ (d : Fin r → ℤ) (σ : ℕ → ℕ) (i : Mˣ) (e : Equiv.Perm (Fin n)),
 StrictMono σ ∧ (∀ k, 0 < σ k) ∧ i ∈ K ∧
 Filter.Tendsto (fun k => left (σ k)) Filter.atTop (nhds i) ∧
 Filter.Tendsto (fun k => fun j => (lam (σ k) j : ℝ) / (σ k : ℝ))
   Filter.atTop (nhds (fun j => -(d j : ℝ))) ∧
 (∀ u, ∑ j, χ u j * d j = w (e u)) ∧
 (∀ k, fil i (fun u => ∑ j, χ u j * d j) k = fil A w k) ∧
 (∀ G : Subgroup Mˣ, IsClosed (G : Set Mˣ) → K ⊆ (G : Set Mˣ) →
   (∀ s : F, s ≠ 0 → ∃ g ∈ G, (g : M) = co A w s) →
   (∀ (z : Fin r → ℤ) (s : F), s ≠ 0 →
     ∃ g ∈ G, (g : M) = Matrix.diagonal (fun u => s ^ (∑ j, χ u j*z j))) →
   ∃ g ∈ G, ∀ s : F, co A w s = (g : M) *
     Matrix.diagonal (fun u => s ^ (∑ j, χ u j*d j)) * (↑g⁻¹ : M)) ∧
 ∀ (B : Type u₄) [MulAction Mˣ B] (p : (Fin r → ℝ) → B) (C : Set B),
 (∀ g ∈ K, ∀ Y ∈ C, g • Y = Y) →
 ∀ Y ∈ C, (∃ y, p y = Y) → Y ∈ Set.range (fun y => i • p y)))) := by
  classical
  refine ⟨?_, ?_⟩
  · intro F _ n M co fil G hG A B w z hA hB
    exact part1_main G hG A B w z hA hB
  · intro F _ _ r n χ hinj
    have hspan : Submodule.span ℤ (Set.range χ) = ⊤ := span_chi_eq_top F r n χ hinj
    refine ⟨hspan, ?_⟩
    intro π hπ0 hπ1 M co fil A w K hK left right lam hdecomp
    have hKne : K.Nonempty := ⟨left 1, (hdecomp 1 Nat.one_pos).1⟩
    -- Express standard basis of Fin r → ℤ in terms of χ
    have hcoef : ∀ j : Fin r, ∃ c : Fin n → ℤ, (Pi.single j (1 : ℤ) : Fin r → ℤ) = ∑ u : Fin n, c u • χ u := by
      intro j
      have hm : (Pi.single j (1 : ℤ) : Fin r → ℤ) ∈ Submodule.span ℤ (Set.range χ) := by
        rw [hspan]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hm
      obtain ⟨c, hc⟩ := hm
      exact ⟨c, hc.symm⟩
    choose c hc using hcoef
    have hlam_recover : ∀ (v : Fin r → ℤ) (j : Fin r),
        v j = ∑ u : Fin n, c j u * (∑ l : Fin r, χ u l * v l) := by
      intro v j
      have hv : v j = ∑ l : Fin r, (Pi.single j (1 : ℤ) : Fin r → ℤ) l * v l := by
        simp [Pi.single_apply]
      rw [hv, hc j]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
    -- Uniform matrix entry bound on K and A
    let entryNorm : Mˣ → ℝ := fun g =>
      1 + (∑ a : Fin n, ∑ b : Fin n, (‖(g : M) a b‖ + ‖(↑g⁻¹ : M) a b‖))
    have hentry_cont : Continuous entryNorm := by
      have hval : Continuous (fun g : Mˣ => (g : M)) := Units.continuous_val
      have hinv : Continuous (fun g : Mˣ => (↑g⁻¹ : M)) :=
        Units.continuous_val.comp continuous_inv
      exact continuous_const.add (cont_finset_sum Finset.univ
        (fun a (g : Mˣ) => ∑ b : Fin n, (‖(g : M) a b‖ + ‖(↑g⁻¹ : M) a b‖)) fun a _ =>
        cont_finset_sum Finset.univ (fun b (g : Mˣ) => ‖(g : M) a b‖ + ‖(↑g⁻¹ : M) a b‖) fun b _ =>
          (((continuous_apply b).comp ((continuous_apply a).comp hval)).norm.add
            (((continuous_apply b).comp ((continuous_apply a).comp hinv)).norm)))
    obtain ⟨gmax, _, hgmax⟩ := hK.exists_isMaxOn hKne hentry_cont.continuousOn
    let B₀ : ℝ := max (entryNorm gmax) (entryNorm A)
    have hB₀1 : 1 ≤ B₀ := by
      have : 1 ≤ entryNorm A := by
        dsimp [entryNorm]
        have : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, (‖(A : M) a b‖ + ‖(↑A⁻¹ : M) a b‖) :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
        linarith
      exact this.trans (le_max_right _ _)
    let B : ℝ := B₀ * B₀
    have hB1 : 1 ≤ B := by nlinarith
    have hbound_entry : ∀ g : Mˣ, entryNorm g ≤ B₀ →
        ∀ a b : Fin n, ‖(g : M) a b‖ ≤ B₀ ∧ ‖(↑g⁻¹ : M) a b‖ ≤ B₀ := by
      intro g hg a b
      have hterm : ‖(g : M) a b‖ + ‖(↑g⁻¹ : M) a b‖ ≤
          ∑ i : Fin n, ∑ j : Fin n, (‖(g : M) i j‖ + ‖(↑g⁻¹ : M) i j‖) := by
        have h1 : ‖(g : M) a b‖ + ‖(↑g⁻¹ : M) a b‖ ≤
            ∑ j : Fin n, (‖(g : M) a j‖ + ‖(↑g⁻¹ : M) a j‖) :=
          Finset.single_le_sum (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ b)
        have h2 : (∑ j : Fin n, (‖(g : M) a j‖ + ‖(↑g⁻¹ : M) a j‖)) ≤
            ∑ i : Fin n, ∑ j : Fin n, (‖(g : M) i j‖ + ‖(↑g⁻¹ : M) i j‖) :=
          Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ a)
        exact h1.trans h2
      have h1 : 0 ≤ ‖(g : M) a b‖ := norm_nonneg _
      have h2 : 0 ≤ ‖(↑g⁻¹ : M) a b‖ := norm_nonneg _
      dsimp [entryNorm] at hg
      exact ⟨by linarith, by linarith⟩
    have hA_le : ∀ a b, ‖(A : M) a b‖ ≤ B₀ ∧ ‖(↑A⁻¹ : M) a b‖ ≤ B₀ :=
      hbound_entry A (le_max_right _ _)
    have hK_le : ∀ g ∈ K, ∀ a b, ‖(g : M) a b‖ ≤ B₀ ∧ ‖(↑g⁻¹ : M) a b‖ ≤ B₀ :=
      fun g hgK => hbound_entry g ((hgmax hgK).trans (le_max_left _ _))
    have hmul_le : ∀ X Y : M, (∀ a b, ‖X a b‖ ≤ B₀) → (∀ a b, ‖Y a b‖ ≤ B₀) →
        ∀ a b, ‖(X * Y) a b‖ ≤ B := by
      intro X Y hX hY a b
      rw [Matrix.mul_apply]
      refine ultrametric_sum_norm_le Finset.univ _ (by positivity) fun l _ => ?_
      rw [norm_mul]
      exact mul_le_mul (hX a l) (hY l b) (norm_nonneg _) (by linarith)
    let μ : ℕ → Fin n → ℤ := fun k u => ∑ j : Fin r, χ u j * lam k j
    let α : ℕ → Fin n → ℤ := fun k u => -(k : ℤ) * w u
    let C₁ : ℝ := (2 * (n : ℝ) * Real.log B) / (-Real.log ‖π‖)
    have hC₁_nn : 0 ≤ C₁ := by
      dsimp [C₁]
      exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hB1))
        (neg_nonneg.mpr (Real.log_neg hπ0 hπ1).le)
    have hperm_bound : ∀ k : ℕ, 0 < k → ∃ ek : Equiv.Perm (Fin n),
        ∀ u : Fin n, |(μ k u : ℝ) + (k : ℝ) * (w (ek u) : ℝ)| ≤ 2 * C₁ := by
      intro k hk
      obtain ⟨hLk, hRk, hEqk⟩ := hdecomp k hk
      have hpow_α : Matrix.diagonal (fun u => (π ^ (-(k : ℤ))) ^ w u) =
          Matrix.diagonal (fun u => π ^ α k u) := by
        ext u v
        by_cases huv : u = v
        · subst huv
          simp only [Matrix.diagonal_apply_eq, α]
          rw [← zpow_mul]
        · simp [Matrix.diagonal_apply_ne _ huv]
      dsimp [co] at hEqk
      rw [hpow_α] at hEqk
      have hsand1 : Matrix.diagonal (fun u => π ^ α k u) =
          ((↑A⁻¹ : M) * (left k : M)) * Matrix.diagonal (fun u => π ^ μ k u) *
            ((right k : M) * (A : M)) := by
        calc Matrix.diagonal (fun u => π ^ α k u)
            = (↑A⁻¹ : M) * ((A : M) * Matrix.diagonal (fun u => π ^ α k u) * (↑A⁻¹ : M)) * (A : M) := by
              calc Matrix.diagonal (fun u => π ^ α k u)
                  = ((↑A⁻¹ : M) * (A : M)) * Matrix.diagonal (fun u => π ^ α k u) *
                      ((↑A⁻¹ : M) * (A : M)) := by
                    rw [Units.inv_mul, Matrix.one_mul, Matrix.mul_one]
                _ = (↑A⁻¹ : M) * ((A : M) * Matrix.diagonal (fun u => π ^ α k u) * (↑A⁻¹ : M)) * (A : M) := by
                    noncomm_ring
          _ = (↑A⁻¹ : M) * ((left k : M) * Matrix.diagonal (fun u => π ^ μ k u) * (right k : M)) * (A : M) := by
              rw [hEqk]
          _ = ((↑A⁻¹ : M) * (left k : M)) * Matrix.diagonal (fun u => π ^ μ k u) *
                ((right k : M) * (A : M)) := by noncomm_ring
      have hsand2 : Matrix.diagonal (fun u => π ^ μ k u) =
          ((↑(left k)⁻¹ : M) * (A : M)) * Matrix.diagonal (fun u => π ^ α k u) *
            ((↑A⁻¹ : M) * (↑(right k)⁻¹ : M)) := by
        calc Matrix.diagonal (fun u => π ^ μ k u)
            = (↑(left k)⁻¹ : M) * ((left k : M) * Matrix.diagonal (fun u => π ^ μ k u) * (right k : M)) *
                (↑(right k)⁻¹ : M) := by
              calc Matrix.diagonal (fun u => π ^ μ k u)
                  = ((↑(left k)⁻¹ : M) * (left k : M)) * Matrix.diagonal (fun u => π ^ μ k u) *
                      ((right k : M) * (↑(right k)⁻¹ : M)) := by
                    rw [Units.inv_mul, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
                _ = (↑(left k)⁻¹ : M) * ((left k : M) * Matrix.diagonal (fun u => π ^ μ k u) * (right k : M)) *
                      (↑(right k)⁻¹ : M) := by noncomm_ring
          _ = (↑(left k)⁻¹ : M) * ((A : M) * Matrix.diagonal (fun u => π ^ α k u) * (↑A⁻¹ : M)) *
                (↑(right k)⁻¹ : M) := by rw [← hEqk]
          _ = ((↑(left k)⁻¹ : M) * (A : M)) * Matrix.diagonal (fun u => π ^ α k u) *
                ((↑A⁻¹ : M) * (↑(right k)⁻¹ : M)) := by noncomm_ring
      let pα := Tuple.sort (α k)
      let pμ := Tuple.sort (μ k)
      have hpref : ∀ m : ℕ, (hm : m ≤ n) →
          |((∑ a : Fin m, μ k (pμ ⟨a.val, Nat.lt_of_lt_of_le a.isLt hm⟩) : ℤ) : ℝ) -
            ((∑ a : Fin m, α k (pα ⟨a.val, Nat.lt_of_lt_of_le a.isLt hm⟩) : ℤ) : ℝ)| ≤ C₁ := by
        intro m hm
        have hb1 := diag_sandwich_prefix_bound hπ0 hπ1 hB1
          (hmul_le _ _ (fun a b => (hA_le a b).2) (fun a b => (hK_le _ hLk a b).1))
          (hmul_le _ _ (fun a b => (hK_le _ hRk a b).1) (fun a b => (hA_le a b).1))
          hsand1 m hm
        have hb2 := diag_sandwich_prefix_bound hπ0 hπ1 hB1
          (hmul_le _ _ (fun a b => (hK_le _ hLk a b).2) (fun a b => (hA_le a b).1))
          (hmul_le _ _ (fun a b => (hA_le a b).2) (fun a b => (hK_le _ hRk a b).2))
          hsand2 m hm
        exact abs_sub_le_iff.mpr ⟨hb1, hb2⟩
      have hpoint : ∀ l : Fin n, |(μ k (pμ l) : ℝ) - (α k (pα l) : ℝ)| ≤ 2 * C₁ := by
        intro l
        have h1 := hpref (l.val + 1) (Nat.succ_le_of_lt l.isLt)
        have h2 := hpref l.val (le_of_lt l.isLt)
        have hsplit1 : (∑ a : Fin (l.val + 1), μ k (pμ ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.succ_le_of_lt l.isLt)⟩)) =
            (∑ a : Fin l.val, μ k (pμ ⟨a.val, Nat.lt_of_lt_of_le a.isLt (le_of_lt l.isLt)⟩)) + μ k (pμ l) := by
          rw [Fin.sum_univ_castSucc]
          rfl
        have hsplit2 : (∑ a : Fin (l.val + 1), α k (pα ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.succ_le_of_lt l.isLt)⟩)) =
            (∑ a : Fin l.val, α k (pα ⟨a.val, Nat.lt_of_lt_of_le a.isLt (le_of_lt l.isLt)⟩)) + α k (pα l) := by
          rw [Fin.sum_univ_castSucc]
          rfl
        rw [hsplit1, hsplit2] at h1
        push_cast at h1 h2
        rw [abs_le] at h1 h2 ⊢
        exact ⟨by linarith, by linarith⟩
      refine ⟨pμ.symm.trans pα, fun u => ?_⟩
      have hpu := hpoint (pμ.symm u)
      have heq1 : pμ (pμ.symm u) = u := pμ.apply_symm_apply u
      have heq2 : pα (pμ.symm u) = (pμ.symm.trans pα) u := rfl
      rw [heq1, heq2] at hpu
      have hα_cast : (α k ((pμ.symm.trans pα) u) : ℝ) = -((k : ℝ) * (w ((pμ.symm.trans pα) u) : ℝ)) := by
        dsimp [α]; push_cast; ring
      rw [hα_cast, sub_neg_eq_add] at hpu
      exact hpu
    -- Clause 2.2: uniform bound |(lam k j : ℝ) / k| ≤ C
    let Wmax : ℝ := ∑ u : Fin n, |(w u : ℝ)|
    let Cmax : ℝ := ∑ j : Fin r, ∑ u : Fin n, |(c j u : ℝ)|
    let Cbound : ℝ := Cmax * (Wmax + 2 * C₁)
    have hCbound_nn : 0 ≤ Cbound := by
      refine mul_nonneg ?_ ?_
      · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      · exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by linarith)
    have hlam_bound : ∀ k : ℕ, 0 < k → ∀ j : Fin r, |(lam k j : ℝ) / (k : ℝ)| ≤ Cbound := by
      intro k hk j
      obtain ⟨ek, hek⟩ := hperm_bound k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hμ_ub : ∀ u : Fin n, |(μ k u : ℝ)| / (k : ℝ) ≤ Wmax + 2 * C₁ := by
        intro u
        have h1 := hek u
        have hw_le : |(w (ek u) : ℝ)| ≤ Wmax :=
          Finset.single_le_sum (f := fun v : Fin n => |(w v : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (ek u))
        have htri : |(μ k u : ℝ)| ≤ (k : ℝ) * |(w (ek u) : ℝ)| + 2 * C₁ := by
          have := abs_sub_abs_le_abs_sub (μ k u : ℝ) (-((k : ℝ) * (w (ek u) : ℝ)))
          rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos hk_pos] at this
          linarith
        rw [div_le_iff₀ hk_pos]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      have hrec : (lam k j : ℝ) / (k : ℝ) = ∑ u : Fin n, (c j u : ℝ) * ((μ k u : ℝ) / (k : ℝ)) := by
        have h := congrArg (fun z : ℤ => (z : ℝ) / (k : ℝ)) (hlam_recover (lam k) j)
        dsimp [μ] at h ⊢
        push_cast at h ⊢
        rw [h, Finset.sum_div]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [hrec]
      calc |∑ u : Fin n, (c j u : ℝ) * ((μ k u : ℝ) / (k : ℝ))|
          ≤ ∑ u : Fin n, |(c j u : ℝ) * ((μ k u : ℝ) / (k : ℝ))| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ u : Fin n, |(c j u : ℝ)| * (|(μ k u : ℝ)| / (k : ℝ)) := by
            refine Finset.sum_congr rfl fun u _ => by
              rw [abs_mul, abs_div, abs_of_pos hk_pos]
        _ ≤ ∑ u : Fin n, |(c j u : ℝ)| * (Wmax + 2 * C₁) :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hμ_ub u) (abs_nonneg _)
        _ = (∑ u : Fin n, |(c j u : ℝ)|) * (Wmax + 2 * C₁) := (Finset.sum_mul _ _ _).symm
        _ ≤ Cbound := by
            refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by linarith))
            exact Finset.single_le_sum (f := fun j' : Fin r => ∑ u : Fin n, |(c j' u : ℝ)|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    refine ⟨⟨Cbound, hCbound_nn, hlam_bound⟩, ?_⟩
    -- Extract positive subsequence σ₁ with constant permutation e
    have ek_all : ∀ m : ℕ, ∃ ek : Equiv.Perm (Fin n),
        ∀ u : Fin n, |(μ (m + 1) u : ℝ) + ((m + 1 : ℕ) : ℝ) * (w (ek u) : ℝ)| ≤ 2 * C₁ :=
      fun m => hperm_bound (m + 1) (Nat.succ_pos m)
    choose eSeq heSeq using ek_all
    have hex_inf_perm : ∃ e : Equiv.Perm (Fin n), {m : ℕ | eSeq m = e}.Infinite := by
      obtain ⟨e, he⟩ := Finite.exists_infinite_fiber eSeq
      exact ⟨e, Set.infinite_coe_iff.mp (by simpa [Set.preimage] using he)⟩
    obtain ⟨e, he_inf⟩ := hex_inf_perm
    let τ₁ : ℕ → ℕ := Nat.nth (fun m => eSeq m = e)
    have hτ₁_mono : StrictMono τ₁ := Nat.nth_strictMono he_inf
    have hτ₁_mem : ∀ k : ℕ, eSeq (τ₁ k) = e := fun k => Nat.nth_mem_of_infinite he_inf k
    let σ₁ : ℕ → ℕ := fun k => τ₁ k + 1
    have hσ₁_mono : StrictMono σ₁ := fun a b hab => Nat.succ_lt_succ (hτ₁_mono hab)
    have hσ₁_pos : ∀ k : ℕ, 0 < σ₁ k := fun k => Nat.succ_pos _
    have hσ₁_bound : ∀ (k : ℕ) (u : Fin n),
        |(μ (σ₁ k) u : ℝ) + (σ₁ k : ℝ) * (w (e u) : ℝ)| ≤ 2 * C₁ := by
      intro k u
      have := heSeq (τ₁ k) u
      rwa [hτ₁_mem k] at this
    -- Extract subsequence σ₂ along which left (σ₁ (σ₂ k)) converges to i ∈ K
    haveI : FirstCountableTopology M :=
      show FirstCountableTopology (Fin n → Fin n → F) from inferInstance
    haveI : FirstCountableTopology Mᵐᵒᵖ :=
      MulOpposite.opHomeomorph.symm.isInducing.firstCountableTopology
    haveI : FirstCountableTopology Mˣ := Units.isInducing_embedProduct.firstCountableTopology
    obtain ⟨i, hiK, σ₂, hσ₂_mono, hleft_conv⟩ :=
      hK.tendsto_subseq (x := fun k => left (σ₁ k)) (fun k => (hdecomp (σ₁ k) (hσ₁_pos k)).1)
    let σ : ℕ → ℕ := fun k => σ₁ (σ₂ k)
    have hσ_mono : StrictMono σ := hσ₁_mono.comp hσ₂_mono
    have hσ_pos : ∀ k : ℕ, 0 < σ k := fun k => hσ₁_pos (σ₂ k)
    have hσ_bound : ∀ (k : ℕ) (u : Fin n),
        |(μ (σ k) u : ℝ) + (σ k : ℝ) * (w (e u) : ℝ)| ≤ 2 * C₁ :=
      fun k u => hσ₁_bound (σ₂ k) u
    have hσ_tendsto_atTop : Tendsto (fun k : ℕ => (σ k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hσ_mono.tendsto_atTop
    have hμ_tendsto : ∀ u : Fin n,
        Tendsto (fun k : ℕ => (μ (σ k) u : ℝ) / (σ k : ℝ)) atTop (nhds (-(w (e u) : ℝ))) := by
      intro u
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hev : ∀ᶠ k : ℕ in atTop, (2 * C₁ + 1) / ε < (σ k : ℝ) :=
        hσ_tendsto_atTop.eventually_gt_atTop ((2 * C₁ + 1) / ε)
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      refine ⟨N, fun k hk => ?_⟩
      have hσk_pos : (0 : ℝ) < (σ k : ℝ) := Nat.cast_pos.mpr (hσ_pos k)
      rw [Real.dist_eq, sub_neg_eq_add]
      have hrew : (μ (σ k) u : ℝ) / (σ k : ℝ) + (w (e u) : ℝ) =
          ((μ (σ k) u : ℝ) + (σ k : ℝ) * (w (e u) : ℝ)) / (σ k : ℝ) := by
        field_simp
      rw [hrew, abs_div, abs_of_pos hσk_pos]
      have hb := hσ_bound k u
      have hgt := hN k hk
      rw [div_lt_iff₀ hε] at hgt
      rw [div_lt_iff₀ hσk_pos]
      nlinarith
    let d : Fin r → ℤ := fun j => ∑ u : Fin n, c j u * w (e u)
    have hlam_tendsto_j : ∀ j : Fin r,
        Tendsto (fun k : ℕ => (lam (σ k) j : ℝ) / (σ k : ℝ)) atTop (nhds (-(d j : ℝ))) := by
      intro j
      have hrec : (fun k : ℕ => (lam (σ k) j : ℝ) / (σ k : ℝ)) =
          fun k : ℕ => ∑ u : Fin n, (c j u : ℝ) * ((μ (σ k) u : ℝ) / (σ k : ℝ)) := by
        ext k
        have h := congrArg (fun z : ℤ => (z : ℝ) / (σ k : ℝ)) (hlam_recover (lam (σ k)) j)
        dsimp [μ] at h ⊢
        push_cast at h ⊢
        rw [h, Finset.sum_div]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [hrec]
      have hlim : -(d j : ℝ) = ∑ u : Fin n, (c j u : ℝ) * (-(w (e u) : ℝ)) := by
        dsimp [d]; push_cast; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [hlim]
      exact tendsto_sum_finset Finset.univ _ _ fun u _ => (hμ_tendsto u).const_mul (c j u : ℝ)
    have hlam_tendsto : Tendsto (fun k : ℕ => fun j : Fin r => (lam (σ k) j : ℝ) / (σ k : ℝ))
        atTop (nhds (fun j : Fin r => -(d j : ℝ))) :=
      tendsto_pi_nhds.mpr hlam_tendsto_j
    have hchi_d : ∀ u : Fin n, ∑ j : Fin r, χ u j * d j = w (e u) := by
      intro u
      have ht1 : Tendsto (fun k : ℕ => (μ (σ k) u : ℝ) / (σ k : ℝ)) atTop
          (nhds (∑ j : Fin r, (χ u j : ℝ) * (-(d j : ℝ)))) := by
        have hrew : (fun k : ℕ => (μ (σ k) u : ℝ) / (σ k : ℝ)) =
            fun k : ℕ => ∑ j : Fin r, (χ u j : ℝ) * ((lam (σ k) j : ℝ) / (σ k : ℝ)) := by
          ext k
          dsimp [μ]
          push_cast
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hrew]
        exact tendsto_sum_finset Finset.univ _ _ fun j _ => (hlam_tendsto_j j).const_mul (χ u j : ℝ)
      have heqR := tendsto_nhds_unique ht1 (hμ_tendsto u)
      have heqR' : ((∑ j : Fin r, χ u j * d j : ℤ) : ℝ) = (w (e u) : ℝ) := by
        push_cast
        have : ∑ j : Fin r, (χ u j : ℝ) * (-(d j : ℝ)) = -∑ j : Fin r, (χ u j : ℝ) * (d j : ℝ) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      exact Int.cast_injective (α := ℝ) heqR'
    -- Clause 2.5: fil i (fun u => ∑ j, χ u j * d j) m = fil A w m
    let w' : Fin n → ℤ := fun u => ∑ j : Fin r, χ u j * d j
    have hAi_upper : ∀ v u : Fin n, w v < w' u → ((↑A⁻¹ : M) * (i : M)) v u = 0 := by
      intro v u hvu
      have hvu_e : w v < w (e u) := by rwa [← hchi_d u]
      have hconv1 : Tendsto (fun k : ℕ => ((↑A⁻¹ : M) * (left (σ k) : M)) v u)
          atTop (nhds (((↑A⁻¹ : M) * (i : M)) v u)) := by
        have hcont : Continuous fun g : Mˣ => ((↑A⁻¹ : M) * (g : M)) v u := by
          have hv : Continuous fun g : Mˣ => (g : M) := Units.continuous_val
          have hm : Continuous fun X : M => ((↑A⁻¹ : M) * X) v u :=
            (continuous_apply u).comp ((continuous_apply v).comp (continuous_mat_mul continuous_const continuous_id))
          exact hm.comp hv
        exact hcont.continuousAt.tendsto.comp hleft_conv
      have hconv0 : Tendsto (fun k : ℕ => ((↑A⁻¹ : M) * (left (σ k) : M)) v u) atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hπ_lt : Tendsto (fun m : ℕ => B * ‖π‖ ^ m) atTop (nhds 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hπ0.le hπ1).const_mul B
        obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hπ_lt) ε hε)
        obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hσ_tendsto_atTop.eventually_gt_atTop ((M₀ : ℝ) + 2 * C₁ + 1))
        refine ⟨K₀, fun k hk => ?_⟩
        obtain ⟨_, hRk, hEqk⟩ := hdecomp (σ k) (hσ_pos k)
        have hpow_α : Matrix.diagonal (fun l => (π ^ (-(σ k : ℤ))) ^ w l) =
            Matrix.diagonal (fun l => π ^ α (σ k) l) := by
          ext a b
          by_cases hab : a = b
          · subst hab
            simp only [Matrix.diagonal_apply_eq, α]
            rw [← zpow_mul]
          · simp [Matrix.diagonal_apply_ne _ hab]
        dsimp [co] at hEqk
        rw [hpow_α] at hEqk
        have hrel : ((↑A⁻¹ : M) * (left (σ k) : M)) * Matrix.diagonal (fun l => π ^ μ (σ k) l) =
            Matrix.diagonal (fun l => π ^ α (σ k) l) * ((↑A⁻¹ : M) * (↑(right (σ k))⁻¹ : M)) := by
          calc ((↑A⁻¹ : M) * (left (σ k) : M)) * Matrix.diagonal (fun l => π ^ μ (σ k) l)
              = (↑A⁻¹ : M) * ((left (σ k) : M) * Matrix.diagonal (fun l => π ^ μ (σ k) l) *
                  (right (σ k) : M)) * (↑(right (σ k))⁻¹ : M) := by
                calc ((↑A⁻¹ : M) * (left (σ k) : M)) * Matrix.diagonal (fun l => π ^ μ (σ k) l)
                    = (↑A⁻¹ : M) * (left (σ k) : M) * Matrix.diagonal (fun l => π ^ μ (σ k) l) *
                        ((right (σ k) : M) * (↑(right (σ k))⁻¹ : M)) := by
                      rw [Units.mul_inv, Matrix.mul_one, Matrix.mul_assoc]
                  _ = (↑A⁻¹ : M) * ((left (σ k) : M) * Matrix.diagonal (fun l => π ^ μ (σ k) l) *
                        (right (σ k) : M)) * (↑(right (σ k))⁻¹ : M) := by noncomm_ring
            _ = (↑A⁻¹ : M) * ((A : M) * Matrix.diagonal (fun l => π ^ α (σ k) l) * (↑A⁻¹ : M)) *
                  (↑(right (σ k))⁻¹ : M) := by rw [← hEqk]
            _ = Matrix.diagonal (fun l => π ^ α (σ k) l) * ((↑A⁻¹ : M) * (↑(right (σ k))⁻¹ : M)) := by
                calc (↑A⁻¹ : M) * ((A : M) * Matrix.diagonal (fun l => π ^ α (σ k) l) * (↑A⁻¹ : M)) *
                      (↑(right (σ k))⁻¹ : M)
                    = ((↑A⁻¹ : M) * (A : M)) * Matrix.diagonal (fun l => π ^ α (σ k) l) *
                        ((↑A⁻¹ : M) * (↑(right (σ k))⁻¹ : M)) := by noncomm_ring
                  _ = Matrix.diagonal (fun l => π ^ α (σ k) l) * ((↑A⁻¹ : M) * (↑(right (σ k))⁻¹ : M)) := by
                      rw [Units.inv_mul, Matrix.one_mul]
        have hent := congrArg (fun Z : M => Z v u) hrel
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hent
        have hπ_ne0 : π ≠ 0 := norm_ne_zero_iff.mp hπ0.ne'
        have hπ_ne : π ^ μ (σ k) u ≠ 0 := zpow_ne_zero _ hπ_ne0
        have hexpr : ((↑A⁻¹ : M) * (left (σ k) : M)) v u =
            π ^ (α (σ k) v - μ (σ k) u) * ((↑A⁻¹ : M) * (↑(right (σ k))⁻¹ : M)) v u := by
          apply mul_right_cancel₀ hπ_ne
          let r_entry : F := ((↑A⁻¹ : M) * (↑(right (σ k))⁻¹ : M)) v u
          change ((↑A⁻¹ : M) * (left (σ k) : M)) v u * π ^ μ (σ k) u =
            (π ^ (α (σ k) v - μ (σ k) u) * r_entry) * π ^ μ (σ k) u
          have hent' : ((↑A⁻¹ : M) * (left (σ k) : M)) v u * π ^ μ (σ k) u =
              π ^ α (σ k) v * r_entry := hent
          rw [hent']
          calc π ^ α (σ k) v * r_entry
              = (π ^ (α (σ k) v - μ (σ k) u) * π ^ μ (σ k) u) * r_entry := by
                rw [← zpow_add₀ hπ_ne0, sub_add_cancel]
            _ = (π ^ (α (σ k) v - μ (σ k) u) * r_entry) * π ^ μ (σ k) u := by ring
        rw [dist_zero_right, hexpr, norm_mul, norm_zpow]
        have hR_ub : ‖((↑A⁻¹ : M) * (↑(right (σ k))⁻¹ : M)) v u‖ ≤ B :=
          hmul_le _ _ (fun a b => (hA_le a b).2) (fun a b => (hK_le _ hRk a b).2) v u
        have hexp_ge : (M₀ : ℤ) ≤ α (σ k) v - μ (σ k) u := by
          have hb := (abs_le.mp (hσ_bound k u)).2
          have hgt := hK₀ k hk
          have hw_diff : (1 : ℝ) ≤ (w (e u) : ℝ) - (w v : ℝ) := by
            have : w v + 1 ≤ w (e u) := by omega
            exact_mod_cast (show (1 : ℤ) ≤ w (e u) - w v by omega)
          have hσ_nn : (0 : ℝ) ≤ (σ k : ℝ) := Nat.cast_nonneg _
          have hreal : (M₀ : ℝ) < ((α (σ k) v - μ (σ k) u : ℤ) : ℝ) := by
            dsimp [α]
            push_cast
            have : (σ k : ℝ) ≤ (σ k : ℝ) * ((w (e u) : ℝ) - (w v : ℝ)) := by nlinarith
            linarith
          have : (M₀ : ℤ) < α (σ k) v - μ (σ k) u := by exact_mod_cast hreal
          omega
        have hπ_ub : ‖π‖ ^ (α (σ k) v - μ (σ k) u) ≤ ‖π‖ ^ M₀ := by
          rw [← zpow_natCast]
          exact zpow_le_zpow_right_of_le_one₀ hπ0 hπ1.le hexp_ge
        have htot : ‖π‖ ^ (α (σ k) v - μ (σ k) u) * ‖((↑A⁻¹ : M) * (↑(right (σ k))⁻¹ : M)) v u‖ ≤
            B * ‖π‖ ^ M₀ := by
          calc ‖π‖ ^ (α (σ k) v - μ (σ k) u) * ‖((↑A⁻¹ : M) * (↑(right (σ k))⁻¹ : M)) v u‖
              ≤ ‖π‖ ^ M₀ * B := mul_le_mul hπ_ub hR_ub (norm_nonneg _) (pow_nonneg hπ0.le _)
            _ = B * ‖π‖ ^ M₀ := mul_comm _ _
        have hM₀_lt : B * ‖π‖ ^ M₀ < ε := by
          have := hM₀ M₀ le_rfl
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by linarith) (pow_nonneg hπ0.le _))] at this
          exact this
        exact lt_of_le_of_lt htot hM₀_lt
      exact tendsto_nhds_unique hconv1 hconv0
    have hfil_eq : ∀ m : ℤ, fil i w' m = fil A w m := by
      intro m
      have hle_sub : filSub i w' m ≤ filSub A w m := by
        intro x hx
        have h1 : (∀ k x, x ∈ filSub i w' k → (1 : M).mulVec x ∈ filSub A w k) := by
          rw [maps_filSub_iff]
          intro v u hvu
          simpa only [Matrix.mul_one] using hAi_upper v u hvu
        simpa [Matrix.one_mulVec] using h1 m x hx
      have hfinrank : ∀ (U : Mˣ) (wt : Fin n → ℤ),
          Module.finrank F (filSub U wt m) = (Finset.univ.filter fun u : Fin n => m ≤ wt u).card := by
        intro U wt
        let S := Finset.univ.filter fun u : Fin n => m ≤ wt u
        let vcol : ↥S → (Fin n → F) := fun u => fun j => (U : M) j u.1
        have hspan_eq : filSub U wt m = Submodule.span F (Set.range vcol) := by
          dsimp [filSub]
          congr 1
          ext x
          simp only [Set.mem_setOf_eq, Set.mem_range, Subtype.exists, S, Finset.mem_filter,
            Finset.mem_univ, true_and, vcol]
          constructor
          · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
          · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
        have hli : LinearIndependent F vcol := by
          rw [Fintype.linearIndependent_iff]
          intro f hf u
          have hmul := congrArg (fun x : Fin n → F => ((↑U⁻¹ : M).mulVec x) u.1) hf
          rw [Matrix.mulVec_zero, Pi.zero_apply] at hmul
          have hlhs : ((↑U⁻¹ : M).mulVec (∑ a : ↥S, f a • vcol a)) u.1 = f u := by
            simp only [Matrix.mulVec_sum, Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
            have hcol : ∀ a : ↥S, ((↑U⁻¹ : M).mulVec (vcol a)) u.1 = if u.1 = a.1 then 1 else 0 := by
              intro a
              have h1 : ((↑U⁻¹ : M).mulVec (vcol a)) u.1 = ((↑U⁻¹ : M) * (U : M)) u.1 a.1 := rfl
              rw [h1, Units.inv_mul, Matrix.one_apply]
            simp_rw [hcol]
            rw [Finset.sum_eq_single u]
            · simp
            · intro a _ hau
              have : u.1 ≠ a.1 := fun h => hau (Subtype.ext h.symm)
              simp [this]
            · intro hu_mem; exact False.elim (hu_mem (Finset.mem_univ u))
          rwa [hlhs] at hmul
        rw [hspan_eq, finrank_span_eq_card hli, Fintype.card_coe]
      have hcard_eq : (Finset.univ.filter fun u : Fin n => m ≤ w' u).card =
          (Finset.univ.filter fun v : Fin n => m ≤ w v).card := by
        simp_rw [show ∀ u, w' u = w (e u) from hchi_d]
        refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          exact hu
        · intro u₁ _ u₂ _ heq
          exact e.injective heq
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          exact ⟨e.symm v, by simpa using hv, e.apply_symm_apply v⟩
      exact Submodule.eq_of_le_of_finrank_eq hle_sub ((hfinrank i w').trans (hcard_eq.trans (hfinrank A w).symm))
    refine ⟨d, σ, i, e, hσ_mono, hσ_pos, hiK, hleft_conv, hlam_tendsto, hchi_d, hfil_eq, ?_, ?_⟩
    · -- Clause 2.6
      intro G hG hKG hcoA hdiagG
      have hiG : i ∈ G := hKG hiK
      have hcoi : ∀ s : F, s ≠ 0 → ∃ g ∈ G, (g : M) = coMat i w' s := by
        intro s hs
        obtain ⟨t, htG, ht⟩ := hdiagG d s hs
        refine ⟨i * t * i⁻¹, G.mul_mem (G.mul_mem hiG htG) (G.inv_mem hiG), ?_⟩
        simp only [coMat, Units.val_mul, ht, w']
      obtain ⟨h, hhG, _, _, hinter⟩ := (part1_main G hG A i w w' hcoA hcoi).2 (fun k => (hfil_eq k).symm)
      refine ⟨h * i, G.mul_mem hhG hiG, fun s => ?_⟩
      have hinv : ((h * i)⁻¹ : Mˣ) = i⁻¹ * h⁻¹ := mul_inv_rev h i
      change coMat A w s = _
      rw [← hinter s]
      dsimp [coMat, w']
      rw [hinv, Units.val_mul (i⁻¹) (h⁻¹)]
      noncomm_ring
    · -- Clause 2.7
      intro B _ p C hfix Y hYC ⟨y, hy⟩
      refine ⟨y, ?_⟩
      dsimp
      rw [hy]
      exact hfix i hiK Y hYC

section UniverseObstruction

/-- If the base field `F : Type u` admits no injective map into `A : Type v` (e.g. when `v < u`
and `#F > Cardinal.univ.{v}`), then every commutative `F`-algebra `A` in `Type v` is `Subsingleton`. -/
theorem subsingleton_algebra_of_no_embedding.{u, v}
    (F : Type u) [Field F] (A : Type v) [CommRing A] [Algebra F A]
    (hno : ¬ ∃ f : F → A, Function.Injective f) :
    Subsingleton A := by
  by_contra hns
  rw [not_subsingleton_iff_nontrivial] at hns
  exact hno ⟨algebraMap F A, (algebraMap F A).injective⟩

/-- Formal universe-polymorphism obstruction: if `(F : Type u)` has cardinality exceeding every
type in `Type v`, then quantifying test `F`-algebras over `(A : Type v)` makes torus character
injectivity hold vacuously even for the zero character matrix `χ = 0` (`r = 1`), where
`Submodule.span ℤ (Set.range χ) = ⊥ ≠ ⊤`. Consequently, test algebras in Part 2 must live in
`Type u` (or `Type (max u v)`). -/
theorem torus_injectivity_vacuous_of_no_embedding.{u, v}
    (F : Type u) [Field F]
    (hno : ∀ (A : Type v), ¬ ∃ f : F → A, Function.Injective f) (n : ℕ) :
    let χ : Fin n → Fin 1 → ℤ := 0
    (∀ (A : Type v) [CommRing A] [Algebra F A],
      Function.Injective (fun t : Fin 1 → Aˣ => fun i : Fin n => ∏ j, (t j) ^ (χ i j))) ∧
    Submodule.span ℤ (Set.range χ) ≠ ⊤ := by
  intro χ
  refine ⟨?_, ?_⟩
  · intro A _ _
    have hsub : Subsingleton A := subsingleton_algebra_of_no_embedding F A (hno A)
    intro t₁ t₂ _
    funext j
    exact Units.ext (@Subsingleton.elim A hsub (t₁ j) (t₂ j))
  · intro htop
    have hmem : (fun _ : Fin 1 => (1 : ℤ)) ∈ (⊤ : Submodule ℤ (Fin 1 → ℤ)) := trivial
    rw [← htop] at hmem
    have hzero : Submodule.span ℤ (Set.range χ) ≤ ⊥ := by
      rw [Submodule.span_le]
      rintro x ⟨_, rfl⟩
      exact (Submodule.mem_bot ℤ).mpr rfl
    have hbot : (fun _ : Fin 1 => (1 : ℤ)) = 0 := (Submodule.mem_bot ℤ).mp (hzero hmem)
    exact one_ne_zero (congrFun hbot 0)

end UniverseObstruction

end Xinghan.HcCocharacterApartment
