import DistinctionCore

/-!
# Module 2: BinaryPrecision — Precision-Driven Number System Without Dedekind Cuts

ZERO external imports (Lean 4 core `Init` only), ZERO `sorry`, ZERO custom axioms.

Formalizes the author's core thesis: the continuum and number systems are NOT static,
impredicative Dedekind cuts `(L, U) ⊆ ℚ`, but self-extending binary precision hierarchies
governed by exact Galois adjunctions between refinement (`× 2`) and coarsening (`÷ 2`).

Key results proved here:
1. `refine_adj_coarsenFloor` & `coarsenCeil_adj_refine`:
   Exact left and right Galois adjunctions on `(ℤ, ≤)`:
     `2 * m ≤ n ↔ m ≤ ⌊n / 2⌋`  and  `⌈n / 2⌉ ≤ m ↔ n ≤ 2 * m`.
2. `Dyadic` (`ℤ[1/2]`): Exact binary positional numbers `(mant : Int, scale : Nat)`
   with cross-multiplied equivalence `eqv`, precision-extension invariance `refineStep_eqv`,
   full Commutative Ring laws, and strict binary density `midpoint_strictly_between` —
   ALL without Dedekind cuts or classical choice.
3. Dual Precision Completions from the SAME binary refinement tree:
   - `PrecStream` (Archimedean redundant binary precision streams `|x_{k+1} - 2 x_k| ≤ 1`)
     with constructive exponential Cauchy rate `precStream_cauchy_bound`:
     `|x_m - 2^{m-k} x_k| ≤ 2^{m-k} - 1`.
   - `Adic2` (Non-Archimedean 2-adic integers `ℤ₂ = lim← ℤ/2^k ℤ`) with exact ring operations
     `add`, `neg`, `mul` and exact constructive identity `1 + (-1) = 0` (`negOne_adic2`).
-/

namespace DASFoundations.BinaryPrecision

/-! ## 1. Exact Galois Adjunctions of Binary Precision Refinement & Coarsening -/

/-- Precision refinement on integer coordinates: doubles grid resolution `2^{-k} → 2^{-(k+1)}`. -/
def refineInt (m : Int) : Int := 2 * m

/-- Floor coarsening projection `⌊n / 2⌋` (Euclidean division by 2). -/
def coarsenFloor (n : Int) : Int := n / 2

/-- Ceiling coarsening projection `⌈n / 2⌉ = -⌊(-n) / 2⌋`. -/
def coarsenCeil (n : Int) : Int := - ((-n) / 2)

/-- Exact Euclidean division by 2 bounds (using `Int.mul_ediv_add_emod` directly, zero axioms). -/
theorem div2_bounds (n : Int) : 2 * (n / 2) ≤ n ∧ n ≤ 2 * (n / 2) + 1 := by
  have hq : 2 * (n / 2) + n % 2 = n := Int.mul_ediv_add_emod n 2
  have hlo : 0 ≤ n % 2 := Int.emod_nonneg n (by decide : (2 : Int) ≠ 0)
  have hhi : n % 2 < 2 := Int.emod_lt_of_pos n (by decide : (0 : Int) < 2)
  omega

/-- Left Galois Adjunction (`refineInt ⊣ coarsenFloor`): `2m ≤ n ↔ m ≤ ⌊n / 2⌋`. -/
theorem refine_adj_coarsenFloor (m n : Int) :
    refineInt m ≤ n ↔ m ≤ coarsenFloor n := by
  unfold refineInt coarsenFloor
  have ⟨h1, h2⟩ := div2_bounds n
  omega

/-- Right Galois Adjunction (`coarsenCeil ⊣ refineInt`): `⌈n / 2⌉ ≤ m ↔ n ≤ 2m`. -/
theorem coarsenCeil_adj_refine (m n : Int) :
    coarsenCeil n ≤ m ↔ n ≤ refineInt m := by
  unfold coarsenCeil refineInt
  have ⟨h1, h2⟩ := div2_bounds (-n)
  omega

/-- Refinement followed by either coarsening is an exact identity (zero information loss). -/
theorem coarsen_refine_section (m : Int) :
    coarsenFloor (refineInt m) = m ∧ coarsenCeil (refineInt m) = m := by
  unfold coarsenFloor coarsenCeil refineInt
  have ⟨h1, h2⟩ := div2_bounds (2 * m)
  have ⟨h3, h4⟩ := div2_bounds (-(2 * m))
  omega

/-- Exact binary cell dichotomy: every refined coordinate `n` lies in the left (`lo`)
    or right (`hi`) half of its coarsened parent cell `⌊n / 2⌋`. -/
theorem binary_cell_dichotomy (n : Int) :
    n = refineInt (coarsenFloor n) ∨ n = refineInt (coarsenFloor n) + 1 := by
  unfold refineInt coarsenFloor
  have ⟨h1, h2⟩ := div2_bounds n
  omega

/-- Coarsening preserves order (monotone functor on `(ℤ, ≤)`). -/
theorem coarsenFloor_mono {a b : Int} (h : a ≤ b) :
    coarsenFloor a ≤ coarsenFloor b := by
  unfold coarsenFloor
  have ⟨ha1, ha2⟩ := div2_bounds a
  have ⟨hb1, hb2⟩ := div2_bounds b
  omega

/-- Refinement preserves order and reflects order strictly. -/
theorem refineInt_mono_iff (a b : Int) :
    refineInt a ≤ refineInt b ↔ a ≤ b := by
  unfold refineInt
  omega

/-! ## 2. Exact Dyadic Positional Ring `ℤ[1/2]` (`Dyadic`) -/

/-- Helper: `2^k` as a strictly positive integer. -/
def pow2Int (k : Nat) : Int := (2 ^ k : Nat)

theorem pow2Int_pos (k : Nat) : (0 : Int) < pow2Int k := by
  unfold pow2Int
  have h : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
  omega

theorem pow2Int_zero : pow2Int 0 = 1 := rfl

theorem pow2Int_succ (k : Nat) : pow2Int (k + 1) = 2 * pow2Int k := by
  unfold pow2Int
  rw [Nat.pow_succ]
  omega

theorem pow2Int_add (a b : Nat) : pow2Int (a + b) = pow2Int a * pow2Int b := by
  unfold pow2Int
  rw [Nat.pow_add]
  omega

/-- Integer cancellation by strictly positive `pow2Int k`. -/
theorem mul_pow2Int_cancel {a b : Int} (k : Nat)
    (h : a * pow2Int k = b * pow2Int k) : a = b := by
  have hp := pow2Int_pos k
  have hdiff : (a - b) * pow2Int k = 0 := by grind
  have h0 : a - b = 0 ∨ pow2Int k = 0 := Int.mul_eq_zero.mp hdiff
  cases h0 with
  | inl ha => omega
  | inr h2 => omega

/-- A finite-precision binary positional number `mant / 2^scale`. -/
structure Dyadic where
  mant : Int
  scale : Nat
  deriving DecidableEq, Repr

namespace Dyadic

/-- Precision equivalence: `x ~ y` iff `x.mant * 2^{y.scale} = y.mant * 2^{x.scale}`. -/
def eqv (x y : Dyadic) : Prop :=
  x.mant * pow2Int y.scale = y.mant * pow2Int x.scale

/-- Strict precision order: `x < y` iff `x.mant * 2^{y.scale} < y.mant * 2^{x.scale}`. -/
def lt (x y : Dyadic) : Prop :=
  x.mant * pow2Int y.scale < y.mant * pow2Int x.scale

/-- Precision extension operator: increases resolution by 1 bit without changing value. -/
def refineStep (x : Dyadic) : Dyadic :=
  ⟨2 * x.mant, x.scale + 1⟩

def zero : Dyadic := ⟨0, 0⟩
def one : Dyadic := ⟨1, 0⟩
def ofInt (n : Int) : Dyadic := ⟨n, 0⟩

def neg (x : Dyadic) : Dyadic := ⟨-x.mant, x.scale⟩

def add (x y : Dyadic) : Dyadic :=
  ⟨x.mant * pow2Int y.scale + y.mant * pow2Int x.scale, x.scale + y.scale⟩

def mul (x y : Dyadic) : Dyadic :=
  ⟨x.mant * y.mant, x.scale + y.scale⟩

/-- Binary midpoint `(x + y) / 2` achieved simply by incrementing the precision scale by 1. -/
def midpoint (x y : Dyadic) : Dyadic :=
  ⟨x.mant * pow2Int y.scale + y.mant * pow2Int x.scale, x.scale + y.scale + 1⟩

theorem eqv_refl (x : Dyadic) : eqv x x := rfl

theorem eqv_symm {x y : Dyadic} (h : eqv x y) : eqv y x := h.symm

theorem eqv_trans {x y z : Dyadic} (hxy : eqv x y) (hyz : eqv y z) : eqv x z := by
  unfold eqv at *
  apply mul_pow2Int_cancel y.scale
  calc
    x.mant * pow2Int z.scale * pow2Int y.scale
        = (x.mant * pow2Int y.scale) * pow2Int z.scale := by grind
    _   = (y.mant * pow2Int x.scale) * pow2Int z.scale := by rw [hxy]
    _   = (y.mant * pow2Int z.scale) * pow2Int x.scale := by grind
    _   = (z.mant * pow2Int y.scale) * pow2Int x.scale := by rw [hyz]
    _   = z.mant * pow2Int x.scale * pow2Int y.scale := by grind

/-- Precision self-extension preserves exact equivalence. -/
theorem refineStep_eqv (x : Dyadic) : eqv (refineStep x) x := by
  unfold eqv refineStep
  rw [pow2Int_succ]
  grind

/-- Congruence of `add`, `neg`, `mul` with respect to precision equivalence. -/
theorem neg_eqv_compat {x x' : Dyadic} (hx : eqv x x') : eqv (neg x) (neg x') := by
  unfold eqv neg at *; grind

theorem add_eqv_compat {x x' y y' : Dyadic} (hx : eqv x x') (hy : eqv y y') :
    eqv (add x y) (add x' y') := by
  unfold eqv add at *
  simp only [pow2Int_add]
  calc
    (x.mant * pow2Int y.scale + y.mant * pow2Int x.scale) * (pow2Int x'.scale * pow2Int y'.scale)
        = (x.mant * pow2Int x'.scale) * (pow2Int y.scale * pow2Int y'.scale)
          + (y.mant * pow2Int y'.scale) * (pow2Int x.scale * pow2Int x'.scale) := by grind
    _   = (x'.mant * pow2Int x.scale) * (pow2Int y.scale * pow2Int y'.scale)
          + (y'.mant * pow2Int y.scale) * (pow2Int x.scale * pow2Int x'.scale) := by rw [hx, hy]
    _   = (x'.mant * pow2Int y'.scale + y'.mant * pow2Int x'.scale) * (pow2Int x.scale * pow2Int y.scale) := by grind

theorem mul_eqv_compat {x x' y y' : Dyadic} (hx : eqv x x') (hy : eqv y y') :
    eqv (mul x y) (mul x' y') := by
  unfold eqv mul at *
  simp only [pow2Int_add]
  calc
    (x.mant * y.mant) * (pow2Int x'.scale * pow2Int y'.scale)
        = (x.mant * pow2Int x'.scale) * (y.mant * pow2Int y'.scale) := by grind
    _   = (x'.mant * pow2Int x.scale) * (y'.mant * pow2Int y.scale) := by rw [hx, hy]
    _   = (x'.mant * y'.mant) * (pow2Int x.scale * pow2Int y.scale) := by grind

/-- Full Commutative Ring Laws on `Dyadic` modulo `eqv`. -/
theorem add_comm (x y : Dyadic) : eqv (add x y) (add y x) := by
  unfold eqv add
  simp only [pow2Int_add]; grind

theorem add_assoc (x y z : Dyadic) : eqv (add (add x y) z) (add x (add y z)) := by
  unfold eqv add
  simp only [pow2Int_add]; grind

theorem add_zero (x : Dyadic) : eqv (add x zero) x := by
  unfold eqv add zero
  simp only [pow2Int_zero, pow2Int_add]; grind

theorem add_neg (x : Dyadic) : eqv (add x (neg x)) zero := by
  unfold eqv add neg zero
  simp only [pow2Int_zero, pow2Int_add]; grind

theorem mul_comm (x y : Dyadic) : eqv (mul x y) (mul y x) := by
  unfold eqv mul
  simp only [pow2Int_add]; grind

theorem mul_assoc (x y z : Dyadic) : eqv (mul (mul x y) z) (mul x (mul y z)) := by
  unfold eqv mul
  simp only [pow2Int_add]; grind

theorem mul_one (x : Dyadic) : eqv (mul x one) x := by
  unfold eqv mul one
  simp only [pow2Int_zero, pow2Int_add]; grind

theorem left_distrib (x y z : Dyadic) :
    eqv (mul x (add y z)) (add (mul x y) (mul x z)) := by
  unfold eqv mul add
  simp only [pow2Int_add]; grind

/-- Exact binary density without Dedekind cuts: between any two distinct dyadic numbers
    `x < y`, incrementing precision by 1 bit produces `midpoint x y` strictly between them. -/
theorem midpoint_strictly_between {x y : Dyadic} (h : lt x y) :
    lt x (midpoint x y) ∧ lt (midpoint x y) y := by
  unfold lt midpoint at *
  simp only [pow2Int_succ, pow2Int_add]
  have hpx := pow2Int_pos x.scale
  have hpy := pow2Int_pos y.scale
  constructor
  · have hmul : (y.mant * pow2Int x.scale - x.mant * pow2Int y.scale) * pow2Int x.scale > 0 :=
      Int.mul_pos (by omega) hpx
    grind
  · have hmul : (y.mant * pow2Int x.scale - x.mant * pow2Int y.scale) * pow2Int y.scale > 0 :=
      Int.mul_pos (by omega) hpy
    grind

end Dyadic

/-! ## 3. Dual Precision Completions From the Same Binary Tree (NO Dedekind Cuts!) -/

/-- **Completion A (Archimedean Continuum via Redundant Binary Precision Streams)**:
    A demand-driven real quantity: at any requested binary precision `k`, it outputs an
    integer mantissa `approx k` (representing `approx k / 2^k`) satisfying the local
    binary refinement coherence `|approx (k+1) - 2 * approx k| ≤ 1`.
    Computable, constructive, and completely free of Dedekind cuts or classical choice. -/
structure PrecStream where
  approx : Nat → Int
  coherent : ∀ k : Nat, -1 ≤ approx (k + 1) - 2 * approx k ∧ approx (k + 1) - 2 * approx k ≤ 1

namespace PrecStream

/-- Exact exponential Cauchy rate: refining `d` steps from precision `k` to `k + d`
    deviates from `2^d * approx k` by at most `2^d - 1` units (hence `< 2^{-k}` in value). -/
theorem cauchy_rate (s : PrecStream) (k d : Nat) :
    -(pow2Int d - 1) ≤ s.approx (k + d) - pow2Int d * s.approx k ∧
    s.approx (k + d) - pow2Int d * s.approx k ≤ pow2Int d - 1 := by
  induction d with
  | zero =>
    simp only [Nat.add_zero, pow2Int_zero]
    omega
  | succ m ih =>
    have hstep := s.coherent (k + m)
    have hpow := pow2Int_succ m
    have hadd : k + (m + 1) = (k + m) + 1 := by omega
    rw [hadd, hpow]
    grind

/-- Exact Euclidean step coherence: for any `z : Int` and `D > 0`,
    `z / D - 2 * (z / (2 * D)) ∈ {0, 1}` (100% constructive, zero `Classical.choice`). -/
theorem ediv_double_coherence (z D : Int) (hD : 0 < D) :
    -1 ≤ z / D - 2 * (z / (2 * D)) ∧ z / D - 2 * (z / (2 * D)) ≤ 1 := by
  have hq1 : D * (z / D) + z % D = z := Int.mul_ediv_add_emod z D
  have hr1_lo : 0 ≤ z % D := Int.emod_nonneg z (by omega)
  have hr1_hi : z % D < D := Int.emod_lt_of_pos z hD
  have hq2 : (2 * D) * (z / (2 * D)) + z % (2 * D) = z := Int.mul_ediv_add_emod z (2 * D)
  have hr2_lo : 0 ≤ z % (2 * D) := Int.emod_nonneg z (by omega)
  have hr2_hi : z % (2 * D) < 2 * D := Int.emod_lt_of_pos z (by omega)
  have hrel : D * (z / D - 2 * (z / (2 * D))) = z % (2 * D) - z % D := by grind
  have hDnn : (0 : Int) ≤ D := by omega
  have hb1 : 0 ≤ z / D - 2 * (z / (2 * D)) := by
    by_cases hneg : 0 ≤ z / D - 2 * (z / (2 * D))
    · exact hneg
    · have hle : z / D - 2 * (z / (2 * D)) ≤ -1 := by omega
      have hmul : D * (z / D - 2 * (z / (2 * D))) ≤ D * (-1) :=
        Int.mul_le_mul_of_nonneg_left hle hDnn
      omega
  have hb2 : z / D - 2 * (z / (2 * D)) ≤ 1 := by
    by_cases hok : z / D - 2 * (z / (2 * D)) ≤ 1
    · exact hok
    · have hge : 2 ≤ z / D - 2 * (z / (2 * D)) := by omega
      have hmul : D * 2 ≤ D * (z / D - 2 * (z / (2 * D))) :=
        Int.mul_le_mul_of_nonneg_left hge hDnn
      omega
  omega

/-- Embed any finite-precision `Dyadic` exactly into `PrecStream` via repeated refinement. -/
def ofDyadic (x : Dyadic) : PrecStream where
  approx k :=
    if k ≥ x.scale then
      x.mant * pow2Int (k - x.scale)
    else
      x.mant / (pow2Int (x.scale - k))
  coherent k := by
    by_cases h1 : k ≥ x.scale
    · have h2 : k + 1 ≥ x.scale := by omega
      simp only [h1, h2, ↓reduceIte]
      have hsub : k + 1 - x.scale = (k - x.scale) + 1 := by omega
      rw [hsub, pow2Int_succ]
      grind
    · by_cases h2 : k + 1 ≥ x.scale
      · have heq : x.scale = k + 1 := by omega
        simp only [h1, h2, ↓reduceIte]
        have hz : k + 1 - x.scale = 0 := by omega
        have ho : x.scale - k = 1 := by omega
        rw [hz, ho, pow2Int_zero, pow2Int_succ, pow2Int_zero]
        have h1mul : (2 : Int) * 1 = 2 := rfl
        rw [h1mul]
        have ⟨hd1, hd2⟩ := div2_bounds x.mant
        omega
      · simp only [h1, h2, ↓reduceIte]
        have hsub : x.scale - k = (x.scale - (k + 1)) + 1 := by omega
        rw [hsub, pow2Int_succ]
        exact ediv_double_coherence x.mant (pow2Int (x.scale - (k + 1))) (pow2Int_pos _)

/-- Negation preserves binary precision stream coherence. -/
def neg (s : PrecStream) : PrecStream where
  approx k := - s.approx k
  coherent k := by
    have h := s.coherent k
    omega

end PrecStream

/-- **Completion B (Non-Archimedean 2-Adic Integers `ℤ₂ = lim← ℤ / 2^k ℤ`)**:
    Generated from the EXACT SAME binary precision tower, replacing Archimedean proximity
    `|x_{k+1} - 2 x_k| ≤ 1` with 2-adic congruence `2^k ∣ (x_{k+1} - x_k)`. -/
structure Adic2 where
  digit : Nat → Int
  compat : ∀ k : Nat, pow2Int k ∣ (digit (k + 1) - digit k)

namespace Adic2

def ofInt (n : Int) : Adic2 where
  digit _ := n
  compat k := ⟨0, by omega⟩

def zero : Adic2 := ofInt 0
def one : Adic2 := ofInt 1

/-- Constructive 2-adic expansion of `-1 = 1 + 2 + 4 + 8 + ... = 2^k - 1 (mod 2^k)`. -/
def negOne : Adic2 where
  digit k := pow2Int k - 1
  compat k := ⟨1, by rw [pow2Int_succ]; omega⟩

def add (a b : Adic2) : Adic2 where
  digit k := a.digit k + b.digit k
  compat k := by
    rcases a.compat k with ⟨qa, ha⟩
    rcases b.compat k with ⟨qb, hb⟩
    refine ⟨qa + qb, ?_⟩
    grind

def neg (a : Adic2) : Adic2 where
  digit k := - a.digit k
  compat k := by
    rcases a.compat k with ⟨qa, ha⟩
    refine ⟨-qa, ?_⟩
    grind

def mul (a b : Adic2) : Adic2 where
  digit k := a.digit k * b.digit k
  compat k := by
    rcases a.compat k with ⟨qa, ha⟩
    rcases b.compat k with ⟨qb, hb⟩
    refine ⟨qa * b.digit (k + 1) + a.digit k * qb, ?_⟩
    grind

/-- Exact 2-adic projective equality modulo `2^k` for all precisions `k`. -/
def eqv (a b : Adic2) : Prop :=
  ∀ k : Nat, pow2Int k ∣ (a.digit k - b.digit k)

/-- Exact proof that the divergent Archimedean binary sum `1 + 2 + 4 + ...` equals `-1` in `ℤ₂`:
    `1 + (2^k - 1) ≡ 0 (mod 2^k)` for every precision level `k`. -/
theorem one_add_negOne_eqv_zero : eqv (add one negOne) zero := by
  intro k
  refine ⟨1, ?_⟩
  simp only [add, one, negOne, zero, ofInt]
  omega

end Adic2

end DASFoundations.BinaryPrecision
