/-
Copyright (c) 2026 constantterm/gln contributors & Xinghan Project Contributors.
Adapted and distilled from https://github.com/makai891124-prog/gln (upstream:
https://github.com/constantterm/gln) under the Apache License, Version 2.0
(SPDX-License-Identifier: Apache-2.0).

Standalone pure-Mathlib (Lean 4.36.0) formalization of five core mathematical
pillars extracted from `gln` (`ForMathlib/*` & `AbcConjecture/Foundations/*`)
for the Xinghan Project (星汉计划) and companion open-source repositories:

1. `ScaleCalibration`: Additive logarithmic scale emergence from discrete
   unit-reuse power comparisons (`mul_log_eq_mul_log_of_pow_le_pow`) and
   Tao's Tensor Power Trick (`le_of_forall_pow_le_pow_mul_exp`).
2. `SurfaceQuasimorphism`: Group quasimorphism defect bounds on commutator /
   conjugacy products and combinatorial color-transition (`changes`) bounds
   underlying Brooks-quasimorphism surface map edge bounds (`PlaneNet`).
3. `RowCutNetwork`: Diagonal/off-diagonal square sum splitting (`prod_sum_diag`)
   and exact horizontal-vs-vertical `RowCut` port-table factorization for
   four-corner planar square networks.
4. `CatZeroFlatRigidity`: Abstract CAT(0)-cone superadditive inner-product
   framework (with automatic `InnerProductSpace ℝ` instance) and the Gram-norm
   saturation flat-subcone rigidity theorem (`exists_isFlat_of_norm_sq_le`).
5. `FermionJordanWigner`: Exact integer-matrix Jordan-Wigner fermionic ladder
   operators satisfying the Canonical Anticommutation Relations (CAR) and
   transpose duality over `ℤ` and arbitrary rings `R`.
-/
import Mathlib

open Filter Finset Function
open scoped BigOperators Matrix RealInnerProductSpace

namespace Xinghan.GlnToolkit

/-! ## 1. Discrete Power-Comparison Scale Calibration & Tensor Power Trick -/

section ScaleCalibration

theorem eventually_mul_log_le_rpow (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x ≤ x ^ ε := by
  filter_upwards [((isLittleO_log_rpow_atTop hε).const_mul_left C).eventuallyLE,
    eventually_ge_atTop 0] with x hle hnonneg
  exact (le_abs_self _).trans (hle.trans_eq (abs_of_nonneg (Real.rpow_nonneg hnonneg ε)))

theorem eventually_mul_log_add_le_mul (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, a * Real.log (n + 1) + b ≤ ε * n := by
  have hsucc := tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [hsucc.eventually (eventually_mul_log_le_rpow (2 * a / ε) one_pos),
    hsucc.eventually_ge_atTop (2 * (b + ε) / ε)] with n hlog hconst
  rw [Real.rpow_one] at hlog
  have hε0 : ε ≠ 0 := hε.ne'
  have h1 : 2 * a * Real.log ((n : ℝ) + 1) ≤ ε * ((n : ℝ) + 1) := by
    have := mul_le_mul_of_nonneg_left hlog hε.le
    field_simp [hε0] at this
    linarith
  have h2 : 2 * (b + ε) ≤ ε * ((n : ℝ) + 1) := by
    have := mul_le_mul_of_nonneg_left hconst hε.le
    field_simp [hε0] at this
    linarith
  linarith

theorem le_of_frequently_nat_mul_le_add_log {a b c d : ℝ}
    (h : ∃ᶠ n : ℕ in atTop, n * a ≤ n * b + c + d * Real.log (n + 1)) : a ≤ b := by
  by_contra! hab
  obtain ⟨n, hle, hsmall⟩ :=
    (h.and_eventually (eventually_mul_log_add_le_mul d (c + 1) (sub_pos.2 hab))).exists
  linarith

theorem le_of_forall_nat_mul_le_add {a b c : ℝ}
    (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b :=
  le_of_frequently_nat_mul_le_add_log (c := c) (d := 0) (.of_forall (by simpa using h))

/-- Adapted from `ForMathlib/Analysis/TensorPowerTrick.lean` (`gln`):
Additive logarithmic scale ratio `a * log N = b * log M` emerges uniquely from
order-preserving comparisons between powers `M^k` and `N^j`. -/
theorem mul_log_eq_mul_log_of_pow_le_pow {a b : ℝ} {M N : ℕ} (hM : 0 < M) (hN : 1 < N)
    (hle : ∀ k j : ℕ, M ^ k ≤ N ^ j → k * a ≤ j * b)
    (hge : ∀ j k : ℕ, N ^ j ≤ M ^ k → j * b ≤ k * a) :
    a * Real.log N = b * Real.log M := by
  have hb_nonneg : 0 ≤ b := by
    simpa using hle 0 1 (by simpa using hN.le)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans hN)
  have hlogN_nonneg : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN.le)
  have hnear (k : ℕ) : |k * (a * Real.log N) - k * (b * Real.log M)| ≤ b * Real.log N := by
    obtain ⟨j, hlower, hupper⟩ := exists_nat_pow_near (Nat.one_le_pow k M hM) hN
    have hMj_pos : (0 : ℝ) < (N ^ j : ℕ) := by
      exact_mod_cast Nat.pow_pos (zero_lt_one.trans hN)
    have hMk_pos : (0 : ℝ) < (M ^ k : ℕ) := by
      exact_mod_cast Nat.pow_pos hM
    have hlog_ge : j * Real.log N ≤ k * Real.log M := by
      simpa [Real.log_pow] using Real.log_le_log hMj_pos (Nat.cast_le.2 hlower)
    have hlog_le : k * Real.log M ≤ (j + 1) * Real.log N := by
      simpa [Real.log_pow] using Real.log_le_log hMk_pos (Nat.cast_le.2 hupper.le)
    have hval_le : (k : ℝ) * a ≤ ((j : ℝ) + 1) * b := by
      simpa [Nat.cast_add, Nat.cast_one] using hle k (j + 1) hupper.le
    have hval_ge : (j : ℝ) * b ≤ (k : ℝ) * a := hge j k hlower
    refine abs_le.2 ⟨?_, ?_⟩
    · nlinarith
    · nlinarith
  apply le_antisymm
  · exact le_of_forall_nat_mul_le_add (c := b * Real.log N) fun k =>
      by linarith [(abs_le.1 (hnear k)).2]
  · exact le_of_forall_nat_mul_le_add (c := b * Real.log N) fun k =>
      by linarith [(abs_le.1 (hnear k)).1]

/-- Tao's Tensor Power Trick with sub-exponential `exp(c + d * log(n + 1))` overhead. -/
theorem le_of_forall_pow_le_pow_mul_exp {x y c d : ℝ} (hy : 0 ≤ y)
    (h : ∀ n : ℕ, x ^ n ≤ y ^ n * Real.exp (c + d * Real.log (n + 1))) : x ≤ y := by
  obtain hx | hx := le_or_gt x 0
  · exact hx.trans hy
  have hy_pos : 0 < y := hy.lt_of_ne fun hzero =>
    hx.not_ge (by simpa [← hzero] using h 1)
  rw [← Real.log_le_log_iff hx hy_pos]
  refine le_of_frequently_nat_mul_le_add_log (c := c) (d := d) (.of_forall fun n => ?_)
  have hpow_pos : 0 < x ^ n := pow_pos hx n
  have hyn_ne : y ^ n ≠ 0 := (pow_pos hy_pos n).ne'
  have hexp_ne : Real.exp (c + d * Real.log (n + 1)) ≠ 0 := (Real.exp_pos _).ne'
  have hlog := Real.log_le_log hpow_pos (h n)
  rw [Real.log_mul hyn_ne hexp_ne, Real.log_pow, Real.log_pow, Real.log_exp] at hlog
  linarith

end ScaleCalibration

/-! ## 2. Brooks-Style Group Quasimorphisms & Combinatorial Color Transitions -/

section SurfaceQuasimorphism

/-- Adapted from `ForMathlib/Combinatorics/SurfaceMap/EdgeBound.lean` (`gln`):
An integer-valued symmetric quasimorphism `φ : G → ℤ` of defect `D` on a group `G`. -/
structure IsQuasimorphism {G : Type*} [Group G] (φ : G → ℤ) (D : ℤ) : Prop where
  add_le : ∀ g h, φ g + φ h ≤ φ (g * h) + D
  inv : ∀ g, φ g⁻¹ = -φ g

namespace IsQuasimorphism

variable {G : Type*} [Group G] {φ : G → ℤ} {D : ℤ}

theorem map_one_eq_zero (hφ : IsQuasimorphism φ D) : φ 1 = 0 := by
  have h := hφ.inv 1
  rw [inv_one] at h
  omega

theorem commutator_bound (hφ : IsQuasimorphism φ D) (a b : G) :
    0 ≤ φ (a * b * a⁻¹ * b⁻¹) + 3 * D := by
  have h1 := hφ.add_le a b
  have h2 := hφ.add_le (a * b) a⁻¹
  have h3 := hφ.add_le (a * b * a⁻¹) b⁻¹
  have ha := hφ.inv a
  have hb := hφ.inv b
  omega

theorem le_mul_commutator_list (hφ : IsQuasimorphism φ D) (g : G) :
    ∀ pairs : List (G × G),
      φ g ≤ φ (g * (pairs.map fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod) +
        4 * (pairs.length : ℤ) * D
  | [] => by simp
  | (a, b) :: tl => by
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [← mul_assoc g (a * b * a⁻¹ * b⁻¹)]
    have hcomm := hφ.commutator_bound a b
    have hstep := hφ.add_le g (a * b * a⁻¹ * b⁻¹)
    have hih := hφ.le_mul_commutator_list (g * (a * b * a⁻¹ * b⁻¹)) tl
    linarith

theorem conj_bound (hφ : IsQuasimorphism φ D) (a r : G) :
    φ r ≤ φ (a * r * a⁻¹) + 2 * D := by
  have h1 := hφ.add_le a r
  have h2 := hφ.add_le (a * r) a⁻¹
  have ha := hφ.inv a
  omega

theorem sum_le_conj_list (hφ : IsQuasimorphism φ D) :
    ∀ triples : List (G × G),
      (triples.map fun p => φ p.2).sum ≤
        φ ((triples.map fun p => p.1 * p.2 * p.1⁻¹).prod) +
          3 * (triples.length : ℤ) * D
  | [] => by
    simp [hφ.map_one_eq_zero]
  | (a, r) :: tl => by
    simp only [List.map_cons, List.sum_cons, List.prod_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    have hconj := hφ.conj_bound a r
    have hih := hφ.sum_le_conj_list tl
    have hadd := hφ.add_le (a * r * a⁻¹) ((tl.map fun p => p.1 * p.2 * p.1⁻¹).prod)
    linarith

end IsQuasimorphism

/-- Number of adjacent color transitions along a word `l : List C`. -/
def changes {C : Type*} [DecidableEq C] : List C → ℕ
  | a :: b :: l => (if a = b then 0 else 1) + changes (b :: l)
  | _ => 0

theorem changes_append {C : Type*} [DecidableEq C] :
    ∀ l m : List C,
      changes l + changes m ≤ changes (l ++ m) ∧
      changes (l ++ m) ≤ changes l + changes m + 1
  | [], m => by simp [changes]
  | [a], [] => by simp [changes]
  | [a], b :: m => by
    simp only [List.singleton_append, changes]
    by_cases hab : a = b
    · simp [hab]
    · simp [hab]
      omega
  | a :: b :: l, m => by
    have ih := changes_append (b :: l) m
    rw [List.cons_append] at ih
    rw [List.cons_append, List.cons_append, changes, changes]
    omega

theorem card_toFinset_le_changes {C : Type*} [DecidableEq C] :
    ∀ l : List C, l.toFinset.card ≤ changes l + 1
  | [] => by simp [changes]
  | [a] => by simp [changes]
  | a :: b :: l => by
    have ih := card_toFinset_le_changes (b :: l)
    rw [List.toFinset_cons, changes]
    by_cases hab : a = b
    · subst hab
      have hmem : a ∈ (a :: l).toFinset := by simp
      rw [Finset.insert_eq_of_mem hmem, ite_eq_left rfl, zero_add]
      exact ih
    · have hcard := Finset.card_insert_le a (b :: l).toFinset
      rw [ite_eq_right hab]
      omega

end SurfaceQuasimorphism

/-! ## 3. Four-Corner Planar `RowCut` Port-Table Factorization -/

section RowCutNetwork

/-- Adapted from `AbcConjecture/Foundations/DiagonalArgument/Splitting/CrossingRouterGadget/RowCut.lean`:
Splits a product of two identical Boolean sums into diagonal squares plus off-diagonal pairs. -/
theorem prod_sum_diag {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (A : Bool → ι → R) (hdiag : ∀ x, A false x = A true x) :
    (∏ b : Bool, ∑ i : ι, A b i) =
      (∑ x : ι, A false x ^ 2) +
        ∑ x : ι, ∑ y ∈ Finset.univ.erase x, A false x * A true y := by
  have hbool : (∏ b : Bool, ∑ i : ι, A b i) =
      (∑ x : ι, A false x) * (∑ y : ι, A true y) := by
    simp [mul_comm]
  rw [hbool, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.add_sum_erase Finset.univ (fun y => A false x * A true y) (Finset.mem_univ x)]
  rw [← hdiag x, sq]

/-- Bijective 2x2 corner indexing of a four-corner planar square gadget:
`row = true` cuts horizontally into `{1, 2}` (`sd = false`) and `{3, 0}` (`sd = true`);
`row = false` cuts vertically into `{1, 3}` (`sd = false`) and `{2, 0}` (`sd = true`). -/
def crossingCorner (row sd b : Bool) : Fin 4 :=
  match row, sd, b with
  | true,  false, false => 1
  | true,  false, true  => 2
  | true,  true,  false => 3
  | true,  true,  true  => 0
  | false, false, false => 1
  | false, false, true  => 3
  | false, true,  false => 2
  | false, true,  true  => 0

/-- Half-plane side coordinate of corner `v : Fin 4` along axis `c` (`false` = column, `true` = row). -/
def sdOf (v : Fin 4) (c : Bool) : Bool :=
  if c then decide (v = 0 ∨ v = 3) else decide (v = 0 ∨ v = 2)

def crossingCornerEquiv (row : Bool) : (Bool × Bool) ≃ Fin 4 where
  toFun p := crossingCorner row p.1 p.2
  invFun v := if row then (sdOf v true, sdOf v false) else (sdOf v false, sdOf v true)
  left_inv := by rintro ⟨_ | _, _ | _⟩ <;> cases row <;> decide
  right_inv := by intro v; fin_cases v <;> cases row <;> decide

/-- Exact horizontal/vertical `RowCut` factorization of a 4-corner planar square network:
summing over the 4 internal edges `u : Bool × Bool → V` equals summing over the 2 cut-wires
`w : Bool → V` and taking the product of the two half-network sums (`sd = false` and `sd = true`). -/
theorem rowCut_factorization {V R : Type*} [Fintype V] [CommSemiring R]
    (B : Fin 4 → V → V → R) (row : Bool) :
    (∑ u : Bool × Bool → V,
        ∏ v : Fin 4, B v (u (false, sdOf v false)) (u (true, sdOf v true))) =
      ∑ w : Bool → V,
        ∏ sd : Bool,
          ∑ i : V,
            ∏ b : Bool,
              let v := crossingCorner row sd b
              if row then B v (w b) i else B v i (w b) := by
  let wireEquiv : (Bool × Bool → V) ≃ ((Bool → V) × (Bool → V)) :=
    { toFun := fun u =>
        if row then (fun b => u (false, b), fun sd => u (true, sd))
        else (fun b => u (true, b), fun sd => u (false, sd))
      invFun := fun p q =>
        if row then (if q.1 then p.2 q.2 else p.1 q.2)
        else (if q.1 then p.1 q.2 else p.2 q.2)
      left_inv := by
        intro u
        funext ⟨c, s⟩
        cases row <;> cases c <;> rfl
      right_inv := by
        rintro ⟨w, g⟩
        cases row <;> exact Prod.ext (funext fun _ => rfl) (funext fun _ => rfl) }
  rw [← Equiv.sum_comp wireEquiv.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hinner (g : Bool → V) :
      (∏ v : Fin 4,
          B v (wireEquiv.symm (w, g) (false, sdOf v false))
              (wireEquiv.symm (w, g) (true, sdOf v true))) =
        ∏ sd : Bool, ∏ b : Bool,
          let v := crossingCorner row sd b
          if row then B v (w b) (g sd) else B v (g sd) (w b) := by
    rw [← Equiv.prod_comp (crossingCornerEquiv row), Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun sd _ => Finset.prod_congr rfl fun b _ => ?_
    cases row <;> cases sd <;> cases b <;> rfl
  simp_rw [hinner]
  exact (Fintype.prod_sum fun sd i =>
    ∏ b : Bool,
      let v := crossingCorner row sd b
      if row then B v (w b) i else B v i (w b)).symm

/-- Corollary: Horizontal cut (`row = true`) and vertical cut (`row = false`) boundary-port
transfer sums evaluate to the exact same partition function. -/
theorem rowCut_horizontal_eq_vertical {V R : Type*} [Fintype V] [CommSemiring R]
    (B : Fin 4 → V → V → R) :
    (∑ w : Bool → V, ∏ sd : Bool, ∑ i : V, ∏ b : Bool,
        B (crossingCorner true sd b) (w b) i) =
      (∑ w : Bool → V, ∏ sd : Bool, ∑ i : V, ∏ b : Bool,
        B (crossingCorner false sd b) i (w b)) := by
  have hT := rowCut_factorization B true
  have hF := rowCut_factorization B false
  simp only [↓reduceIte] at hT hF
  exact hT.symm.trans hF

end RowCutNetwork

/-! ## 4. CAT(0)-Cone Superadditivity & Gram-Saturation Flat Rigidity -/

section CatZeroFlatRigidity

/-- Abstract superadditive inner-product cone capturing the Alexandrov inner-product axioms
proved for general metric `CatZeroCone`s in `ForMathlib/CatZeroCone/{Basic,Associativity,Flat}.lean`. -/
class SuperadditiveCone (X : Type*) extends Zero X, Norm X, Inner ℝ X where
  coneAdd : X → X → X
  inner_comm : ∀ x y : X, ⟪x, y⟫ = ⟪y, x⟫
  inner_zero_left : ∀ x : X, ⟪(0 : X), x⟫ = 0
  inner_self : ∀ x : X, ⟪x, x⟫ = ‖x‖ ^ 2
  inner_self_coneAdd_self : ∀ s z : X, ⟪coneAdd s s, z⟫ = ⟪s, z⟫ + ⟪s, z⟫
  inner_add_inner_le : ∀ z x y : X, ⟪z, x⟫ + ⟪z, y⟫ ≤ ⟪z, coneAdd x y⟫
  inner_coneAdd_rotate : ∀ {x y z : X},
    ⟪z, coneAdd x y⟫ = ⟪z, x⟫ + ⟪z, y⟫ → ⟪x, coneAdd y z⟫ = ⟪x, y⟫ + ⟪x, z⟫

scoped[CatZeroFlat] infixl:65 " ∔ " => Xinghan.GlnToolkit.SuperadditiveCone.coneAdd
open scoped CatZeroFlat

/-- Every real Hilbert / inner-product space is a flat `SuperadditiveCone` under vector addition. -/
noncomputable instance instSuperadditiveConeOfInnerProductSpace
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    SuperadditiveCone E where
  coneAdd x y := x + y
  inner_comm x y := real_inner_comm y x
  inner_zero_left := inner_zero_left
  inner_self := real_inner_self_eq_norm_sq
  inner_self_coneAdd_self s z := inner_add_left s s z
  inner_add_inner_le z x y := (inner_add_right z x y).ge
  inner_coneAdd_rotate {_ _ _} _ := inner_add_right _ _ _

namespace SuperadditiveCone

variable {X : Type*} [SuperadditiveCone X]

def commutant (K : Set X) : Set X :=
  {z | ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ⟪z, x ∔ y⟫ = ⟪z, x⟫ + ⟪z, y⟫}

structure IsFlat (K : Set X) : Prop where
  zero_mem : (0 : X) ∈ K
  coneAdd_mem : ∀ ⦃x y⦄, x ∈ K → y ∈ K → x ∔ y ∈ K
  subset_commutant : K ⊆ commutant K

def centre (S C : Set X) : Set X :=
  {q ∈ C | ∀ x ∈ C, ∀ y ∈ C,
    (∀ k ∈ S, ⟪k, x ∔ y⟫ = ⟪k, x⟫ + ⟪k, y⟫) → ⟪q, x ∔ y⟫ = ⟪q, x⟫ + ⟪q, y⟫}

/-- Adapted from `EuclideanCone.isFlat_centre` in `ForMathlib/CatZeroCone/Flat.lean` (`gln`). -/
theorem isFlat_centre {S C : Set X}
    (hzero : (0 : X) ∈ C) (hsub : S ⊆ C) (hle : C ⊆ commutant S)
    (hclosed : ∀ x ∈ C, ∀ y ∈ C, (∀ k ∈ S, ⟪k, x ∔ y⟫ = ⟪k, x⟫ + ⟪k, y⟫) → x ∔ y ∈ C) :
    IsFlat (centre S C) := by
  have hcommute {z q : X} (hz : z ∈ C) (hq : q ∈ centre S C) (k : X) (hk : k ∈ S) :
      ⟪k, z ∔ q⟫ = ⟪k, z⟫ + ⟪k, q⟫ :=
    inner_coneAdd_rotate <|
      hq.2 k (hsub hk) z hz fun _ hl => inner_coneAdd_rotate (hle hz hl hk)
  have hadditive {z : X} (hz : z ∈ C) : z ∈ commutant (centre S C) :=
    fun p hp q hq => inner_coneAdd_rotate (hq.2 z hz p hp.1 (hcommute hz hp))
  refine ⟨⟨hzero, fun _ _ _ _ _ => by simp [inner_zero_left]⟩,
    fun p q hp hq => ?_, fun z hz => hadditive hz.1⟩
  refine ⟨hclosed p hp.1 q hq.1 (hcommute hp.1 hq), fun x hx y hy h => ?_⟩
  rw [inner_comm (p ∔ q) (x ∔ y), hadditive (hclosed x hx y hy h) hp hq,
    inner_comm (p ∔ q) x, inner_comm (p ∔ q) y,
    hadditive hx hp hq, hadditive hy hp hq,
    inner_comm (x ∔ y) p, inner_comm (x ∔ y) q,
    hp.2 x hx y hy h, hq.2 x hx y hy h,
    inner_comm x p, inner_comm x q, inner_comm y p, inner_comm y q]
  ring

/-- Adapted from `EuclideanCone.exists_isFlat_of_norm_sq_le` in `ForMathlib/CatZeroCone/Flat.lean`:
If `s` majorizes `∑ i, u i` in dual pairing (`∀ z, ∑ i, ⟪u i, z⟫ ≤ ⟪s, z⟫`) while its squared norm
does not exceed the Gram sum `∑ j, ∑ i, ⟪u i, u j⟫`, then all `u i` lie in a common flat subcone. -/
theorem exists_isFlat_of_norm_sq_le {ι : Type*} [Fintype ι] {u : ι → X} {s : X}
    (habove : ∀ z, ∑ i, ⟪u i, z⟫ ≤ ⟪s, z⟫)
    (hshort : ‖s‖ ^ 2 ≤ ∑ j, ∑ i, ⟪u i, u j⟫) :
    ∃ K : Set X, IsFlat K ∧ ∀ i, u i ∈ K := by
  let C : Set X := {z | ⟪s, z⟫ = ∑ i, ⟪u i, z⟫}
  have hu_mem (j : ι) : u j ∈ C := by
    change ⟪s, u j⟫ = ∑ i, ⟪u i, u j⟫
    by_contra hne
    have hlt : ∑ i, ⟪u i, u j⟫ < ⟪s, u j⟫ := lt_of_le_of_ne (habove (u j)) (Ne.symm hne)
    have hsum_lt : ∑ k, ∑ i, ⟪u i, u k⟫ < ∑ k, ⟪s, u k⟫ :=
      Finset.sum_lt_sum (fun k _ => habove (u k)) ⟨j, Finset.mem_univ j, hlt⟩
    have hsum_le : ∑ k, ⟪s, u k⟫ ≤ ‖s‖ ^ 2 := by
      have hs := habove s
      rw [inner_self s] at hs
      simpa only [inner_comm s] using hs
    linarith
  have hs_mem : s ∈ C := by
    change ⟪s, s⟫ = ∑ j, ⟪u j, s⟫
    apply le_antisymm
    · calc ⟪s, s⟫ = ‖s‖ ^ 2 := inner_self s
        _ ≤ ∑ j, ∑ i, ⟪u i, u j⟫ := hshort
        _ = ∑ j, ⟪s, u j⟫ := Finset.sum_congr rfl fun j _ => (hu_mem j).symm
        _ = ∑ j, ⟪u j, s⟫ := Finset.sum_congr rfl fun j _ => inner_comm s (u j)
    · exact habove s
  have hcentral (i : ι) : u i ∈ centre {s} C := by
    refine ⟨hu_mem i, fun x hx y hy h => ?_⟩
    have htotal : ∑ j, ⟪u j, x ∔ y⟫ ≤ ∑ j, (⟪u j, x⟫ + ⟪u j, y⟫) := by
      calc ∑ j, ⟪u j, x ∔ y⟫ ≤ ⟪s, x ∔ y⟫ := habove (x ∔ y)
        _ = ⟪s, x⟫ + ⟪s, y⟫ := h s rfl
        _ = (∑ j, ⟪u j, x⟫) + ∑ j, ⟪u j, y⟫ := by rw [hx, hy]
        _ = ∑ j, (⟪u j, x⟫ + ⟪u j, y⟫) := Finset.sum_add_distrib.symm
    have hge : ⟪u i, x⟫ + ⟪u i, y⟫ ≤ ⟪u i, x ∔ y⟫ := inner_add_inner_le (u i) x y
    by_contra hne
    have hlt : ⟪u i, x⟫ + ⟪u i, y⟫ < ⟪u i, x ∔ y⟫ := lt_of_le_of_ne hge (Ne.symm hne)
    have hstrict := Finset.sum_lt_sum
      (fun j _ => inner_add_inner_le (u j) x y) ⟨i, Finset.mem_univ i, hlt⟩
    linarith
  have hzero_C : (0 : X) ∈ C := by
    show ⟪s, 0⟫ = ∑ i, ⟪u i, 0⟫
    simp [inner_comm _ (0 : X), inner_zero_left]
  refine ⟨centre {s} C, isFlat_centre hzero_C ?_ ?_ ?_, hcentral⟩
  · rintro k (rfl : k = s)
    exact hs_mem
  · intro z _ x hx y hy
    have hxs : x = s := hx
    have hys : y = s := hy
    rw [hxs, hys, inner_comm z (s ∔ s), inner_self_coneAdd_self s z, inner_comm s z]
  · intro x hx y hy h
    show ⟪s, x ∔ y⟫ = ∑ i, ⟪u i, x ∔ y⟫
    rw [h s rfl, hx, hy, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => ((hcentral i).2 x hx y hy h).symm

end SuperadditiveCone

end CatZeroFlatRigidity

/-! ## 5. Exact Integer Jordan-Wigner Fermionic Ladder Operators (CAR) -/

namespace Fermion

open Fintype (equivFin)

section Modes

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Adapted from `ForMathlib/Combinatorics/CreationAnnihilationOperators.lean` (`gln`):
Jordan-Wigner parity string `∏_{ν < μ} (-1)^{h(ν)}` over `ℤ`. -/
noncomputable def sign (h : I → Bool) (μ : I) : ℤ :=
  ∏ ν ∈ Finset.univ.filter (fun ν => equivFin I ν < equivFin I μ),
    if h ν then -1 else 1

/-- Integer-matrix fermionic creation (`b = true`) and annihilation (`b = false`) operators. -/
noncomputable def ladderOperator (μ : I) (b : Bool) :
    Matrix (I → Bool) (I → Bool) ℤ :=
  Matrix.of fun g h => if h μ ≠ b ∧ g = update h μ b then sign h μ else 0

theorem mul_ladderOperator_apply (A : Matrix (I → Bool) (I → Bool) ℤ)
    (μ : I) (b : Bool) (g h : I → Bool) :
    (A * ladderOperator μ b) g h =
      if h μ ≠ b then A g (update h μ b) * sign h μ else 0 := by
  simp [Matrix.mul_apply, ladderOperator, ite_and]

theorem sign_update {h : I → Bool} {ν : I} {b : Bool} (hne : h ν ≠ b) (μ : I) :
    sign (update h ν b) μ =
      (if equivFin I ν < equivFin I μ then -1 else 1) * sign h μ := by
  have hfactor (i : I) :
      (if update h ν b i then (-1 : ℤ) else 1) =
        (if i = ν then -1 else 1) * (if h i then -1 else 1) := by
    by_cases hi : i = ν
    · subst hi
      rw [Function.update_self]
      cases hb : h i <;> cases b <;> simp_all
    · rw [Function.update_of_ne hi]
      simp [hi]
  simp only [sign, hfactor, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_filter,
    Finset.mem_univ, true_and]

omit [DecidableEq I] in
theorem sign_mul_self (h : I → Bool) (μ : I) :
    sign h μ * sign h μ = 1 := by
  unfold sign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun ν _ => ?_
  cases h ν <;> decide

theorem ladderOperator_mul_same_apply (μ : I) (b b' : Bool) (g h : I → Bool) :
    (ladderOperator μ b * ladderOperator μ b') g h =
      if b ≠ b' ∧ h μ = b ∧ g = h then 1 else 0 := by
  rw [mul_ladderOperator_apply]
  by_cases hback : b ≠ b' ∧ h μ = b
  · rcases hback with ⟨hne, rfl⟩
    have hsame : sign (update h μ b') μ = sign h μ := by
      simp [sign_update hne]
    have hupd_upd : update (update h μ b') μ (h μ) = h := by
      ext i
      by_cases hi : i = μ
      · subst hi; simp
      · simp [hi]
    simp [hne, hne.symm, ladderOperator, hsame, hupd_upd, sign_mul_self]
  · have hstuck : h μ = b' ∨ b' = b := by
      cases hb : h μ <;> cases b <;> cases b' <;> simp_all
    have hcond : ¬(b ≠ b' ∧ h μ = b ∧ g = h) := fun ⟨c1, c2, _⟩ => hback ⟨c1, c2⟩
    rw [ite_eq_right hcond]
    rcases hstuck with h1 | rfl
    · simp [h1]
    · simp [ladderOperator]

theorem ladderOperator_mul_apply_of_ne {μ ν : I} (hne : μ ≠ ν)
    (b b' : Bool) (g h : I → Bool) :
    (ladderOperator μ b * ladderOperator ν b') g h =
      if h μ ≠ b ∧ h ν ≠ b' ∧ g = update (update h ν b') μ b then
        (if equivFin I ν < equivFin I μ then -1 else 1) * sign h μ * sign h ν
      else 0 := by
  rw [mul_ladderOperator_apply]
  by_cases hstate : h ν = b'
  · simp [hstate]
  · simp [ladderOperator, sign_update hstate, hne, hstate, mul_comm]

/-- Canonical Anticommutation Relations (CAR) over `ℤ`:
`{c_μ^b, c_ν^{b'}} = δ_{μ,ν} δ_{b ≠ b'} I`. -/
theorem ladderOperator_anticomm (μ ν : I) (b b' : Bool) :
    ladderOperator μ b * ladderOperator ν b' +
      ladderOperator ν b' * ladderOperator μ b =
      if μ = ν ∧ b ≠ b' then 1 else 0 := by
  ext g h
  rw [Matrix.add_apply]
  obtain rfl | hne := eq_or_ne μ ν
  · rw [ladderOperator_mul_same_apply, ladderOperator_mul_same_apply]
    obtain rfl | hdiffer := eq_or_ne b b'
    · simp
    · have hstate : h μ = b ∨ h μ = b' := by
        cases h μ <;> cases b <;> cases b' <;> simp_all
      rcases hstate with hs | hs <;> simp [hs, hdiffer, hdiffer.symm, Matrix.one_apply]
  · have hswitches :
        (h ν ≠ b' ∧ h μ ≠ b ∧ g = update (update h μ b) ν b') ↔
          (h μ ≠ b ∧ h ν ≠ b' ∧ g = update (update h ν b') μ b) := by
      rw [Function.update_comm hne, and_left_comm]
    have hinj : equivFin I μ ≠ equivFin I ν := (equivFin I).injective.ne hne
    have hopposite :
        (if equivFin I ν < equivFin I μ then (-1 : ℤ) else 1) =
          -(if equivFin I μ < equivFin I ν then (-1 : ℤ) else 1) := by
      rcases lt_trichotomy (equivFin I ν) (equivFin I μ) with hlt | heq | hgt
      · simp [hlt, not_lt.2 hlt.le]
      · exact absurd heq.symm hinj
      · simp [hgt, not_lt.2 hgt.le]
    rw [ladderOperator_mul_apply_of_ne hne, ladderOperator_mul_apply_of_ne hne.symm]
    simp only [hswitches, hopposite, hne, false_and, ↓reduceIte, Matrix.zero_apply]
    split_ifs <;> ring

/-- Transpose duality between creation (`true`) and annihilation (`false`) matrices. -/
theorem transpose_ladderOperator (μ : I) :
    (ladderOperator μ true)ᵀ = ladderOperator μ false := by
  ext g h
  simp only [Matrix.transpose_apply, ladderOperator, Matrix.of_apply]
  by_cases hfilled : g μ = false ∧ h = update g μ true
  · rcases hfilled with ⟨hgf, rfl⟩
    have hgn : g μ ≠ true := by simp [hgf]
    have hupd : update (update g μ true) μ false = g := by
      ext i
      by_cases hi : i = μ
      · subst hi; simp [hgf]
      · simp [hi]
    have hsign : sign (update g μ true) μ = sign g μ := by
      simp [sign_update hgn]
    simp [hgn, hupd, hsign]
  · have hnot : ¬(h μ ≠ false ∧ g = update h μ false) := by
      rintro ⟨hht, rfl⟩
      apply hfilled
      have htrue : h μ = true := by cases h μ <;> simp_all
      refine ⟨by simp, ?_⟩
      ext i
      by_cases hi : i = μ
      · subst hi; simp [htrue]
      · simp [hi]
    have hnot' : ¬(g μ ≠ true ∧ h = update g μ true) := by
      rintro ⟨hgn, hupd⟩
      apply hfilled
      exact ⟨by cases hb : g μ <;> simp_all, hupd⟩
    rw [ite_eq_right hnot', ite_eq_right hnot]

/-- Fermionic creation operator over an arbitrary ring `R`. -/
noncomputable def create (R : Type*) [Ring R] (μ : I) :
    Matrix (I → Bool) (I → Bool) R :=
  (Int.castRingHom R).mapMatrix (ladderOperator μ true)

theorem create_anticomm (R : Type*) [Ring R] (μ ν : I) :
    create R μ * create R ν + create R ν * create R μ = 0 := by
  simp only [create, ← map_mul, ← map_add, ladderOperator_anticomm]
  simp

theorem transpose_create_mul (R : Type*) [Ring R] (μ ν : I) :
    (create R μ)ᵀ * create R ν + create R ν * (create R μ)ᵀ =
      if μ = ν then 1 else 0 := by
  have hann : (create R μ)ᵀ = (Int.castRingHom R).mapMatrix (ladderOperator μ false) := by
    ext g h
    simp [create, ← transpose_ladderOperator]
  rw [hann, create, ← map_mul, ← map_mul, ← map_add, ladderOperator_anticomm]
  split_ifs <;> simp_all

end Modes

end Fermion

end Xinghan.GlnToolkit
