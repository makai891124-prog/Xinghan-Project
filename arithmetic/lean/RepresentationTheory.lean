import DistinctionCore
import BinaryPrecision

/-!
# Module 4: RepresentationTheory — Zero-Import Representation Theory of `(ℤ₂)^n`,
# Walsh-Hadamard Spectral Rigidity & 2-Cocycle Emergence of Clifford / Quaternions

ZERO external imports (Lean 4 core `Init` only), ZERO `sorry`, ZERO custom axioms.

Builds representation theory purely from the single binary distinction `Dist` (Module 1):
1. **Arbitrary-Dimension Binary Group `(ℤ₂)^n` (`BVec n`)**:
   Exact Abelian group laws (`bxor_assoc`, `bxor_comm`, `bxor_self`, `bxor_zero`) for ALL `n : Nat`.
2. **Walsh-Hadamard Character Representations `χ_u : (ℤ₂)^n → {±1}`**:
   - Exact homomorphism (`chi_hom_right`), Pontryagin self-duality (`chi_symm`),
   - **Exact Character Orthogonality for ALL dimensions `n`** (`chi_orthogonality`):
     `Σ_{x ∈ (ℤ₂)^n} χ_u(x) χ_v(x) = if u = v then 2^n else 0`.
   - **Exact Walsh-Hadamard Spectral Completeness / Inversion** (`wht_inversion`):
     `Σ_u f̂(u) χ_u(x) = 2^n f(x)` for every function `f : BVec n → Int`.
   - **Exact Parseval / Plancherel Identity** (`wht_parseval`):
     `Σ_u f̂(u)² = 2^n Σ_x f(x)²`.
   - **Exact Spectral Rigidity & Discrete Noether Invariance** (`wht_shift_rigidity`,
     `discrete_noether_zero_mode`): Group translation shifts spectrum purely by a sign `χ_u(g)`,
     preserving `f̂(u)²` identically, and forces `f̂(u) = 0` whenever `f` is `g`-invariant with `χ_u(g) = -1`!
3. **Rigorous Repair of DAS 2026 Theorem 3.12 & Lemma 3.14 via Schur 2-Cocycles**:
   Proves that while `(ℤ₂)²` is strictly Abelian (all ordinary irreps are 1D), twisting by an
   explicit `{±1}` 2-cocycle `α ∈ Z²((ℤ₂)², {±1})` (`cocycle_cond`) induces **exact anticommutation**
   (`cocycle_anticomm`) and generates the exact **Clifford Algebra `Cl_{0,2} ≅ ℍ`** (integer Lipschitz
   quaternions), proving associativity, Hamilton's `i² = j² = k² = ijk = -1`, **Euler's Four-Square
   norm multiplicativity** `N(p·q) = N(p)·N(q)`, and `SU(2)` sandwich rotation invariance (`rotate_neg`,
   `rotate_pure`) — unifying DAS/UNGS directly with the user's `DAS-AGI / HyperWorld` Lean library!
-/

namespace DASFoundations.RepresentationTheory

open DASFoundations BinaryPrecision

/-! ## 1. Arbitrary-Dimension Directional Group `(ℤ₂)^n` (`BVec n`) -/

/-- `n`-dimensional binary vector in `(ℤ₂)^n`, generated recursively from `Dist`. -/
inductive BVec : Nat → Type where
  | nil : BVec 0
  | cons : {n : Nat} → Dist → BVec n → BVec (n + 1)
  deriving DecidableEq, Repr

namespace BVec

/-- Zero (identity) element of `(ℤ₂)^n`. -/
def zero : (n : Nat) → BVec n
  | 0 => .nil
  | n + 1 => .cons .lo (zero n)

/-- Componentwise binary XOR group multiplication on `(ℤ₂)^n`. -/
def xor : {n : Nat} → BVec n → BVec n → BVec n
  | 0, .nil, .nil => .nil
  | _ + 1, .cons a u, .cons b v => .cons (Dist.xor a b) (xor u v)

theorem xor_zero_left {n : Nat} (u : BVec n) : xor (zero n) u = u := by
  induction u with
  | nil => rfl
  | cons a xs ih => simp only [zero, xor, Dist.xor_lo_left, ih]

theorem xor_zero_right {n : Nat} (u : BVec n) : xor u (zero n) = u := by
  induction u with
  | nil => rfl
  | cons a xs ih => simp only [zero, xor, Dist.xor_lo_right, ih]

theorem xor_self {n : Nat} (u : BVec n) : xor u u = zero n := by
  induction u with
  | nil => rfl
  | cons a xs ih => simp only [zero, xor, Dist.xor_self, ih]

theorem xor_comm {n : Nat} (u v : BVec n) : xor u v = xor v u := by
  induction u with
  | nil => cases v; rfl
  | cons a us ih =>
    cases v with
    | cons b vs => simp only [xor, Dist.xor_comm, ih]

theorem xor_assoc {n : Nat} (u v w : BVec n) : xor (xor u v) w = xor u (xor v w) := by
  induction u with
  | nil => cases v; cases w; rfl
  | cons a us ih =>
    cases v with
    | cons b vs =>
      cases w with
      | cons c ws => simp only [xor, Dist.xor_assoc, ih]

/-! ## 2. Exact Summation & Walsh-Hadamard Character Theory Over `(ℤ₂)^n` -/

/-- Exact summation of an integer-valued function over all `2^n` elements of `(ℤ₂)^n`. -/
def sumAll : {n : Nat} → (BVec n → Int) → Int
  | 0, f => f .nil
  | _ + 1, f => sumAll (fun v => f (.cons .lo v)) + sumAll (fun v => f (.cons .hi v))

theorem sumAll_add {n : Nat} (f g : BVec n → Int) :
    sumAll (fun x => f x + g x) = sumAll f + sumAll g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumAll, ih]
    omega

theorem sumAll_const_mul {n : Nat} (c : Int) (f : BVec n → Int) :
    sumAll (fun x => c * f x) = c * sumAll f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumAll, ih]
    grind

theorem sumAll_const {n : Nat} (c : Int) :
    sumAll (n := n) (fun _ => c) = pow2Int n * c := by
  induction n with
  | zero => simp [sumAll, pow2Int_zero]
  | succ k ih =>
    simp only [sumAll, ih, pow2Int_succ]
    grind

/-- Exact translation invariance of Haar summation on `(ℤ₂)^n`:
    `Σ_x f(x ⊕ g) = Σ_x f(x)` for every shift `g ∈ (ℤ₂)^n`. -/
theorem sumAll_shift_invariant {n : Nat} (f : BVec n → Int) (g : BVec n) :
    sumAll (fun x => f (xor x g)) = sumAll f := by
  induction g with
  | nil => rfl
  | cons b gs ih =>
    cases b with
    | lo =>
      simp only [sumAll, xor, Dist.xor_lo_right]
      rw [ih (fun v => f (.cons .lo v)), ih (fun v => f (.cons .hi v))]
    | hi =>
      simp only [sumAll, xor, Dist.xor, Dist.flip]
      rw [ih (fun v => f (.cons .hi v)), ih (fun v => f (.cons .lo v))]
      omega

/-- Exact Fubini exchange of two finite sums over `(ℤ₂)^n`. -/
theorem sumAll_swap {n : Nat} (F : BVec n → BVec n → Int) :
    sumAll (fun u => sumAll (fun x => F u x)) =
      sumAll (fun x => sumAll (fun u => F u x)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumAll]
    rw [sumAll_add, sumAll_add, sumAll_add, sumAll_add]
    rw [ih (fun u x => F (.cons .lo u) (.cons .lo x))]
    rw [ih (fun u x => F (.cons .lo u) (.cons .hi x))]
    rw [ih (fun u x => F (.cons .hi u) (.cons .lo x))]
    rw [ih (fun u x => F (.cons .hi u) (.cons .hi x))]
    omega

/-- Bitwise inner-product factor `(-1)^{a · b}` for single distinctions `a, b`. -/
def bitPairSign : Dist → Dist → Int
  | .hi, .hi => -1
  | _, _ => 1

theorem bitPairSign_symm (a b : Dist) : bitPairSign a b = bitPairSign b a := by
  cases a <;> cases b <;> rfl

theorem bitPairSign_sq (a b : Dist) : bitPairSign a b * bitPairSign a b = 1 := by
  cases a <;> cases b <;> rfl

theorem bitPairSign_xor_right (a b c : Dist) :
    bitPairSign a (Dist.xor b c) = bitPairSign a b * bitPairSign a c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Walsh-Hadamard 1D character representation `χ_u(x) = (-1)^{⟨u, x⟩}` on `(ℤ₂)^n`. -/
def chi : {n : Nat} → BVec n → BVec n → Int
  | 0, .nil, .nil => 1
  | _ + 1, .cons a u, .cons b v => bitPairSign a b * chi u v

theorem chi_sq_one {n : Nat} (u x : BVec n) : chi u x * chi u x = 1 := by
  induction u with
  | nil => cases x; rfl
  | cons a us ih =>
    cases x with
    | cons b xs =>
      simp only [chi]
      have h1 := bitPairSign_sq a b
      have h2 := ih xs
      calc
        bitPairSign a b * chi us xs * (bitPairSign a b * chi us xs)
            = (bitPairSign a b * bitPairSign a b) * (chi us xs * chi us xs) := by grind
        _   = 1 * 1 := by rw [h1, h2]
        _   = 1 := rfl

theorem chi_symm {n : Nat} (u x : BVec n) : chi u x = chi x u := by
  induction u with
  | nil => cases x; rfl
  | cons a us ih =>
    cases x with
    | cons b xs =>
      simp only [chi, bitPairSign_symm, ih]

/-- Every `χ_u` is an exact 1-dimensional group homomorphism `(ℤ₂)^n → ({±1}, *)`. -/
theorem chi_hom_right {n : Nat} (u x y : BVec n) :
    chi u (xor x y) = chi u x * chi u y := by
  induction u with
  | nil => cases x; cases y; rfl
  | cons a us ih =>
    cases x with
    | cons b xs =>
      cases y with
      | cons c ys =>
        simp only [xor, chi, bitPairSign_xor_right, ih]
        grind

theorem chi_hom_left {n : Nat} (u v x : BVec n) :
    chi (xor u v) x = chi u x * chi v x := by
  rw [chi_symm, chi_hom_right, chi_symm x u, chi_symm x v]

theorem chi_zero_right {n : Nat} (u : BVec n) : chi u (zero n) = 1 := by
  induction u with
  | nil => rfl
  | cons a us ih =>
    cases a <;> simp [zero, chi, bitPairSign, ih]

/-- **Exact Character Orthogonality Theorem for ALL Dimensions `n : Nat`**:
    `Σ_{x ∈ (ℤ₂)^n} χ_u(x) · χ_v(x) = if u = v then 2^n else 0`. -/
theorem chi_orthogonality {n : Nat} (u v : BVec n) :
    sumAll (fun x => chi u x * chi v x) = if u = v then pow2Int n else 0 := by
  induction u with
  | nil =>
    cases v
    simp [sumAll, chi, pow2Int_zero]
  | cons a us ih =>
    cases v with
    | cons b vs =>
      simp only [sumAll, chi]
      -- Compute without `funext` via explicit case analysis on both branches
      have hbranch : ∀ d : Dist,
          sumAll (fun x => bitPairSign a d * chi us x * (bitPairSign b d * chi vs x))
            = (bitPairSign a d * bitPairSign b d) * sumAll (fun x => chi us x * chi vs x) := by
        intro d
        cases a <;> cases b <;> cases d <;> simp only [bitPairSign]
        all_goals
          first
          | (have h1 : ∀ x, (1 : Int) * chi us x * (1 * chi vs x) = chi us x * chi vs x := fun _ => by grind
             simp only [h1]; omega)
          | (have h1 : ∀ x, (-1 : Int) * chi us x * (-1 * chi vs x) = chi us x * chi vs x := fun _ => by grind
             simp only [h1]; omega)
          | (have h1 : ∀ x, (1 : Int) * chi us x * (-1 * chi vs x) = (-1) * (chi us x * chi vs x) := fun _ => by grind
             simp only [h1, sumAll_const_mul]; omega)
          | (have h1 : ∀ x, (-1 : Int) * chi us x * (1 * chi vs x) = (-1) * (chi us x * chi vs x) := fun _ => by grind
             simp only [h1, sumAll_const_mul]; omega)
      rw [hbranch .lo, hbranch .hi, ih vs]
      cases a <;> cases b <;> simp only [bitPairSign]
      · -- lo, lo
        by_cases huv : us = vs
        · subst huv; simp [pow2Int_succ]; omega
        · have hne : BVec.cons Dist.lo us ≠ BVec.cons Dist.lo vs := by
            intro h; cases h; exact huv rfl
          simp [huv, hne]
      · -- lo, hi
        have hne : BVec.cons Dist.lo us ≠ BVec.cons Dist.hi vs := by intro h; cases h
        simp [hne]; omega
      · -- hi, lo
        have hne : BVec.cons Dist.hi us ≠ BVec.cons Dist.lo vs := by intro h; cases h
        simp [hne]; omega
      · -- hi, hi
        by_cases huv : us = vs
        · subst huv; simp [pow2Int_succ]; omega
        · have hne : BVec.cons Dist.hi us ≠ BVec.cons Dist.hi vs := by
            intro h; cases h; exact huv rfl
          simp [huv, hne]

/-- Exact Dirac delta sifting over `(ℤ₂)^n`: `Σ_y f(y) · (if x = y then 2^n else 0) = 2^n · f(x)`. -/
theorem sumAll_ite_eq {n : Nat} (f : BVec n → Int) (x : BVec n) (c : Int) :
    sumAll (fun y => f y * (if x = y then c else 0)) = c * f x := by
  induction x with
  | nil => simp [sumAll]; grind
  | cons a xs ih =>
    cases a with
    | lo =>
      simp only [sumAll]
      have hhi : sumAll (fun v => f (.cons .hi v) * (if BVec.cons .lo xs = BVec.cons .hi v then c else 0)) = 0 := by
        have hz : ∀ v, f (.cons .hi v) * (if BVec.cons .lo xs = BVec.cons .hi v then c else 0) = 0 := by
          intro v; simp
        simp only [hz, sumAll_const]; omega
      have hlo : ∀ v, f (.cons .lo v) * (if BVec.cons .lo xs = BVec.cons .lo v then c else 0)
                    = f (.cons .lo v) * (if xs = v then c else 0) := by
        intro v
        by_cases h : xs = v
        · subst h; simp
        · have hne : BVec.cons .lo xs ≠ BVec.cons .lo v := by intro hc; cases hc; exact h rfl
          simp [h, hne]
      simp only [hlo, hhi, ih (fun v => f (.cons .lo v))]
      omega
    | hi =>
      simp only [sumAll]
      have hlo : sumAll (fun v => f (.cons .lo v) * (if BVec.cons .hi xs = BVec.cons .lo v then c else 0)) = 0 := by
        have hz : ∀ v, f (.cons .lo v) * (if BVec.cons .hi xs = BVec.cons .lo v then c else 0) = 0 := by
          intro v; simp
        simp only [hz, sumAll_const]; omega
      have hhi : ∀ v, f (.cons .hi v) * (if BVec.cons .hi xs = BVec.cons .hi v then c else 0)
                    = f (.cons .hi v) * (if xs = v then c else 0) := by
        intro v
        by_cases h : xs = v
        · subst h; simp
        · have hne : BVec.cons .hi xs ≠ BVec.cons .hi v := by intro hc; cases hc; exact h rfl
          simp [h, hne]
      simp only [hhi, hlo, ih (fun v => f (.cons .hi v))]
      omega

/-- Exact unnormalized Walsh-Hadamard Fourier transform on `(ℤ₂)^n`:
    `f̂(u) = Σ_{x ∈ (ℤ₂)^n} f(x) · χ_u(x)`. -/
def wht {n : Nat} (f : BVec n → Int) (u : BVec n) : Int :=
  sumAll (fun x => f x * chi u x)

/-- **Exact Walsh-Hadamard Spectral Completeness / Inversion Theorem**:
    `Σ_{u ∈ (ℤ₂)^n} f̂(u) · χ_u(x) = 2^n · f(x)` for ALL `n`, ALL `f`, ALL `x`! -/
theorem wht_inversion {n : Nat} (f : BVec n → Int) (x : BVec n) :
    sumAll (fun u => wht f u * chi u x) = pow2Int n * f x := by
  unfold wht
  have hpush : ∀ u, sumAll (fun y => f y * chi u y) * chi u x
                  = sumAll (fun y => f y * (chi x u * chi y u)) := by
    intro u
    have hc := sumAll_const_mul (chi u x) (fun y => f y * chi u y)
    have hre : ∀ y, chi u x * (f y * chi u y) = f y * (chi x u * chi y u) := by
      intro y; rw [chi_symm u x, chi_symm u y]; grind
    have hcomm : sumAll (fun y => f y * chi u y) * chi u x
               = chi u x * sumAll (fun y => f y * chi u y) := by grind
    rw [hcomm, ← hc]
    simp only [hre]
  simp only [hpush]
  rw [sumAll_swap (fun u y => f y * (chi x u * chi y u))]
  have hinner : ∀ y, sumAll (fun u => f y * (chi x u * chi y u))
                   = f y * (if x = y then pow2Int n else 0) := by
    intro y
    rw [sumAll_const_mul, chi_orthogonality]
  simp only [hinner]
  exact sumAll_ite_eq f x (pow2Int n)

/-- **Exact Parseval / Plancherel Identity on `(ℤ₂)^n`**:
    `Σ_u f̂(u)² = 2^n · Σ_x f(x)²` in pure integers! -/
theorem wht_parseval {n : Nat} (f : BVec n → Int) :
    sumAll (fun u => wht f u * wht f u) = pow2Int n * sumAll (fun x => f x * f x) := by
  have hstep : ∀ u, wht f u * wht f u = sumAll (fun x => f x * (wht f u * chi u x)) := by
    intro u
    have hc := sumAll_const_mul (wht f u) (fun x => f x * chi u x)
    have hre : ∀ x, wht f u * (f x * chi u x) = f x * (wht f u * chi u x) := fun _ => by grind
    change wht f u * sumAll (fun x => f x * chi u x) = _
    rw [← hc]
    simp only [hre]
  simp only [hstep]
  rw [sumAll_swap (fun u x => f x * (wht f u * chi u x))]
  have hinner : ∀ x, sumAll (fun u => f x * (wht f u * chi u x)) = pow2Int n * (f x * f x) := by
    intro x
    rw [sumAll_const_mul, wht_inversion]
    grind
  simp only [hinner, sumAll_const_mul]

/-- **Exact Spectral Rigidity Theorem (DAS Axiom III)**:
    Translating `f` by any group element `g ∈ (ℤ₂)^n` multiplies each Fourier mode by `χ_u(g)`,
    leaving every spectral power `f̂(u)²` strictly invariant! -/
theorem wht_shift_rigidity {n : Nat} (f : BVec n → Int) (g u : BVec n) :
    wht (fun x => f (xor x g)) u = chi u g * wht f u ∧
    wht (fun x => f (xor x g)) u * wht (fun x => f (xor x g)) u = wht f u * wht f u := by
  have h1 : wht (fun x => f (xor x g)) u = chi u g * wht f u := by
    unfold wht
    dsimp only
    have hshift := sumAll_shift_invariant (fun y => f y * chi u (xor y g)) g
    have hrew : ∀ x, f (xor x g) * chi u (xor (xor x g) g) = f (xor x g) * chi u x := by
      intro x
      rw [xor_assoc, xor_self, xor_zero_right]
    simp only [hrew] at hshift
    rw [hshift]
    have hsplit : ∀ y, f y * chi u (xor y g) = chi u g * (f y * chi u y) := by
      intro y
      rw [chi_hom_right]
      grind
    simp only [hsplit, sumAll_const_mul]
  refine ⟨h1, ?_⟩
  rw [h1]
  have hsq := chi_sq_one u g
  calc
    chi u g * wht f u * (chi u g * wht f u)
        = (chi u g * chi u g) * (wht f u * wht f u) := by grind
    _   = 1 * (wht f u * wht f u) := by rw [hsq]
    _   = wht f u * wht f u := by omega

/-- **Discrete Noether Invariance Theorem (Symmetry = Spectral Zero)**:
    If `f` is invariant under translation `g` (`∀ x, f(x ⊕ g) = f(x)`) and mode `u` is odd
    under `g` (`χ_u(g) = -1`), then the spectral coefficient MUST vanish: `f̂(u) = 0`. -/
theorem discrete_noether_zero_mode {n : Nat} (f : BVec n → Int) (g u : BVec n)
    (hinv : ∀ x, f (xor x g) = f x) (hodd : chi u g = -1) :
    wht f u = 0 := by
  have hrig := (wht_shift_rigidity f g u).1
  have heq : wht (fun x => f (xor x g)) u = wht f u := by
    unfold wht
    simp only [hinv]
  rw [heq, hodd] at hrig
  omega

end BVec

/-! ## 3. Rigorous Repair of DAS 2026 Thm 3.12: Schur 2-Cocycle Twist `(ℤ₂)² → Cl_{0,2} ≅ ℍ` -/

/-- Index type for Klein-4 group `V₄ = (ℤ₂)² = {e, i, j, k}` built directly from `Dist × Dist`. -/
abbrev V4 := Dist × Dist

namespace V4

def e : V4 := (.lo, .lo)
def bi : V4 := (.hi, .lo)
def bj : V4 := (.lo, .hi)
def bk : V4 := (.hi, .hi)

/-- Abelian Klein-4 multiplication (componentwise binary XOR). -/
def mul (a b : V4) : V4 := (Dist.xor a.1 b.1, Dist.xor a.2 b.2)

theorem mul_comm (a b : V4) : mul a b = mul b a := by
  cases a; cases b; simp only [mul, Dist.xor_comm]

theorem mul_assoc (a b c : V4) : mul (mul a b) c = mul a (mul b c) := by
  cases a; cases b; cases c; simp only [mul, Dist.xor_assoc]

/-- Explicit Schur 2-cocycle `α : V₄ × V₄ → {±1}` twisting the commutative binary group
    `(ℤ₂)²` into the non-commutative Clifford algebra `Cl_{0,2} ≅ ℍ` (Hamilton quaternions). -/
def cocycle : V4 → V4 → Int
  | (.lo, .lo), _ => 1
  | _, (.lo, .lo) => 1
  | (.hi, .lo), (.hi, .lo) => -1  -- i * i = -1
  | (.hi, .lo), (.lo, .hi) => 1   -- i * j = +k
  | (.hi, .lo), (.hi, .hi) => -1  -- i * k = -j
  | (.lo, .hi), (.hi, .lo) => -1  -- j * i = -k
  | (.lo, .hi), (.lo, .hi) => -1  -- j * j = -1
  | (.lo, .hi), (.hi, .hi) => 1   -- j * k = +i
  | (.hi, .hi), (.hi, .lo) => 1   -- k * i = +j
  | (.hi, .hi), (.lo, .hi) => -1  -- k * j = -i
  | (.hi, .hi), (.hi, .hi) => -1  -- k * k = -1

/-- `α(a, b) ∈ {+1, -1}` for all `a, b ∈ (ℤ₂)²`. -/
theorem cocycle_unit (a b : V4) : cocycle a b * cocycle a b = 1 := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

/-- **Exact 2-Cocycle Associativity Condition** `α ∈ Z²((ℤ₂)², {±1})`:
    `α(a, b) · α(a ⊕ b, c) = α(a, b ⊕ c) · α(b, c)` for ALL 64 triples `(a, b, c) ∈ V₄³`! -/
theorem cocycle_assoc_condition (a b c : V4) :
    cocycle a b * cocycle (mul a b) c = cocycle a (mul b c) * cocycle b c := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl

/-- **Exact Anticommutation From Commutative `(ℤ₂)²` via 2-Cocycle Twist**:
    For distinct non-identity generators `a, b ∈ {i, j, k}`, even though `a ⊕ b = b ⊕ a`,
    the twisted product acquires an exact sign flip: `α(a, b) = -α(b, a)`! -/
theorem cocycle_anticomm (a b : V4) (ha : a ≠ e) (hb : b ≠ e) (hab : a ≠ b) :
    cocycle a b = - cocycle b a := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp_all [e, cocycle]

/-- Exact negative-definite Clifford signature `e_i² = e_j² = e_k² = -1`. -/
theorem cocycle_sq_neg_one (a : V4) (ha : a ≠ e) : cocycle a a = -1 := by
  rcases a with ⟨a1, a2⟩
  cases a1 <;> cases a2 <;> simp_all [e, cocycle]

end V4

/-- Twisted group algebra `ℤ_α[(ℤ₂)²] ≅ Cl_{0,2} ≅ ℤ[i,j,k]` (integer Lipschitz quaternions),
    derived from scratch solely from `Dist` + the 2-cocycle `V4.cocycle`! -/
structure TwistedQuat where
  w : Int  -- coeff of V4.e  = (lo, lo)
  x : Int  -- coeff of V4.bi = (hi, lo)
  y : Int  -- coeff of V4.bj = (lo, hi)
  z : Int  -- coeff of V4.bk = (hi, hi)
  deriving DecidableEq, Repr

namespace TwistedQuat

def coeff (q : TwistedQuat) : V4 → Int
  | (.lo, .lo) => q.w
  | (.hi, .lo) => q.x
  | (.lo, .hi) => q.y
  | (.hi, .hi) => q.z

/-- Exact twisted group-algebra convolution: `(p * q)_g = Σ_{a ⊕ b = g} α(a, b) p_a q_b`. -/
def mul (p q : TwistedQuat) : TwistedQuat :=
  let sumAt (g : V4) : Int :=
    V4.cocycle V4.e (V4.mul V4.e g) * p.coeff V4.e * q.coeff (V4.mul V4.e g) +
    V4.cocycle V4.bi (V4.mul V4.bi g) * p.coeff V4.bi * q.coeff (V4.mul V4.bi g) +
    V4.cocycle V4.bj (V4.mul V4.bj g) * p.coeff V4.bj * q.coeff (V4.mul V4.bj g) +
    V4.cocycle V4.bk (V4.mul V4.bk g) * p.coeff V4.bk * q.coeff (V4.mul V4.bk g)
  ⟨sumAt V4.e, sumAt V4.bi, sumAt V4.bj, sumAt V4.bk⟩

def conj (q : TwistedQuat) : TwistedQuat := ⟨q.w, -q.x, -q.y, -q.z⟩
def neg (q : TwistedQuat) : TwistedQuat := ⟨-q.w, -q.x, -q.y, -q.z⟩
def normSq (q : TwistedQuat) : Int := q.w * q.w + q.x * q.x + q.y * q.y + q.z * q.z

def one : TwistedQuat := ⟨1, 0, 0, 0⟩
def qi : TwistedQuat := ⟨0, 1, 0, 0⟩
def qj : TwistedQuat := ⟨0, 0, 1, 0⟩
def qk : TwistedQuat := ⟨0, 0, 0, 1⟩

theorem ext {p q : TwistedQuat} (hw : p.w = q.w) (hx : p.x = q.x)
    (hy : p.y = q.y) (hz : p.z = q.z) : p = q := by
  cases p; cases q; cases hw; cases hx; cases hy; cases hz; rfl

/-- Exact Hamilton relations derived purely from the `V4` 2-cocycle twist! -/
theorem hamilton_relations :
    mul qi qi = neg one ∧
    mul qj qj = neg one ∧
    mul qk qk = neg one ∧
    mul qi qj = qk ∧
    mul qj qi = neg qk ∧
    mul (mul qi qj) qk = neg one := by
  decide

/-- Associativity of the 2-cocycle twisted algebra `ℤ_α[(ℤ₂)²]`. -/
theorem mul_assoc (p q r : TwistedQuat) : mul (mul p q) r = mul p (mul q r) := by
  apply ext <;> simp only [mul, coeff, V4.cocycle, V4.mul, V4.e, V4.bi, V4.bj, V4.bk, Dist.xor, Dist.flip] <;> grind

/-- **Euler's Four-Square Multiplicative Norm Identity** `N(p · q) = N(p) · N(q)`
    (algebraic foundation of `SU(2)` zero-defect conservation in `DAS-AGI / HyperWorld`). -/
theorem normSq_mul (p q : TwistedQuat) : normSq (mul p q) = normSq p * normSq q := by
  simp only [normSq, mul, coeff, V4.cocycle, V4.mul, V4.e, V4.bi, V4.bj, V4.bk, Dist.xor, Dist.flip]
  grind

/-- Sandwich rotation `v ↦ q · v · conj q` has `±q` spinor double-cover invariance (`SU(2) → SO(3)`). -/
def rotate (q v : TwistedQuat) : TwistedQuat := mul (mul q v) (conj q)

theorem rotate_neg (q v : TwistedQuat) : rotate (neg q) v = rotate q v := by
  apply ext <;>
    simp only [rotate, neg, conj, mul, coeff, V4.cocycle, V4.mul, V4.e, V4.bi, V4.bj, V4.bk, Dist.xor, Dist.flip] <;>
    grind

theorem rotate_pure (q v : TwistedQuat) (hv : v.w = 0) : (rotate q v).w = 0 := by
  have hw : (rotate q v).w = normSq q * v.w := by
    simp only [rotate, normSq, conj, mul, coeff, V4.cocycle, V4.mul, V4.e, V4.bi, V4.bj, V4.bk, Dist.xor, Dist.flip]
    grind
  rw [hw, hv]; omega

end TwistedQuat

end DASFoundations.RepresentationTheory
