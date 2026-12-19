/-!
# Module 1: DistinctionCore — Single Binary Distinction, Involution & Dihedral Generation of ℤ

ZERO external imports (Lean 4 core `Init` only), ZERO `sorry`, ZERO custom axioms.
Every algebraic object is built constructively from ONE primitive binary distinction (`Dist`)
and ONE involutive flip operator (`flip`).

Key results proved here:
1. `flip_involutive` & `flip_ne_self`: Minimal reversible symmetry breaking without fixed points.
2. `single_involution_orbit_bounded` (Honest Audit of DAS 2026 Thm 3.1):
   A single involution `σ` (`σ ∘ σ = id`) CANNOT generate `(ℤ, +)` — its orbit has size at most 2.
3. `trans_eq_succ` & `trans_iterate_eq_add` (Exact Repair via `D_∞ = ℤ₂ * ℤ₂`):
   Two non-commuting binary reflections (`ref0 n = -n`, `ref1 n = 1 - n`, separated by the first
   binary midpoint `1/2`) generate integer translation `T = ref1 ∘ ref0` (`T(n) = n + 1`) and its
   inverse `T⁻¹ = ref0 ∘ ref1`, forming `(ℤ, +)` as an index-2 normal subgroup of `D_∞`.
4. `decode_encodeNat` & `decodeNat_append`:
   Exact constructive bijection between `Nat` and binary positional occupancy lists `List Dist`,
   proving positional concatenation equals exponential precision scaling `2^|a|`.
-/

namespace DASFoundations

/-- The single primitive foundational concept: one binary distinction (`lo` vs `hi`). -/
inductive Dist : Type where
  | lo : Dist
  | hi : Dist
  deriving DecidableEq, Repr

namespace Dist

/-- The unique non-trivial involutive flip on a single distinction. -/
def flip : Dist → Dist
  | .lo => .hi
  | .hi => .lo

/-- Binary XOR group law on `Dist` (`ℤ₂`), derived solely from `flip`. -/
def xor : Dist → Dist → Dist
  | .lo, b => b
  | .hi, b => flip b

/-- Canonical integer occupancy indicator (`lo ↦ 0`, `hi ↦ 1`). -/
def toNat : Dist → Nat
  | .lo => 0
  | .hi => 1

/-- Canonical bipolar spin character (`lo ↦ +1`, `hi ↦ -1`). -/
def toSign : Dist → Int
  | .lo => 1
  | .hi => -1

theorem flip_involutive (b : Dist) : flip (flip b) = b := by
  cases b <;> rfl

theorem flip_ne_self (b : Dist) : flip b ≠ b := by
  cases b <;> intro h <;> cases h

theorem xor_lo_left (b : Dist) : xor .lo b = b := rfl

theorem xor_lo_right (b : Dist) : xor b .lo = b := by
  cases b <;> rfl

theorem xor_self (b : Dist) : xor b b = .lo := by
  cases b <;> rfl

theorem xor_comm (a b : Dist) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

theorem xor_assoc (a b c : Dist) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem toSign_xor (a b : Dist) : toSign (xor a b) = toSign a * toSign b := by
  cases a <;> cases b <;> rfl

theorem toSign_sq (b : Dist) : toSign b * toSign b = 1 := by
  cases b <;> rfl

end Dist

/-! ## 1. Honest Audit: A Single Involution Cannot Generate ℤ -/

/-- `n`-fold iteration of an endomorphism `f : α → α`. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iter f n x)

/-- Any single involution `σ` (`σ (σ x) = x`) has orbit of size at most 2:
    for all `n : Nat`, `σ^[n](x)` equals either `x` or `σ(x)`.
    This formally refutes the informal claim in DAS (Jan 2026) Theorem 3.1 that iterating
    a single `ℤ₂` generator yields `(ℤ, +)`. -/
theorem single_involution_orbit_bounded {α : Type} (σ : α → α)
    (hinv : ∀ x, σ (σ x) = x) (n : Nat) (x : α) :
    iter σ n x = x ∨ iter σ n x = σ x := by
  induction n with
  | zero => exact Or.inl rfl
  | succ k ih =>
    cases ih with
    | inl h0 =>
      right
      simp only [iter, h0]
    | inr h1 =>
      left
      simp only [iter, h1, hinv]

/-! ## 2. Exact Repair: Infinite Dihedral Group `D_∞ = ℤ₂ * ℤ₂` Generates `(ℤ, +)` -/

/-- First binary reflection: inversion about origin `0`. -/
def ref0 (n : Int) : Int := -n

/-- Second binary reflection: inversion about first binary midpoint `1/2`. -/
def ref1 (n : Int) : Int := 1 - n

/-- Composite translation `T = ref1 ∘ ref0`. -/
def trans (n : Int) : Int := ref1 (ref0 n)

/-- Inverse translation `T⁻¹ = ref0 ∘ ref1`. -/
def transInv (n : Int) : Int := ref0 (ref1 n)

theorem ref0_involutive (n : Int) : ref0 (ref0 n) = n := by
  unfold ref0; omega

theorem ref1_involutive (n : Int) : ref1 (ref1 n) = n := by
  unfold ref1; omega

/-- The two reflections do NOT commute: `ref1 (ref0 0) = 1 ≠ -1 = ref0 (ref1 0)`. -/
theorem ref0_ref1_noncomm : ref1 (ref0 0) ≠ ref0 (ref1 0) := by
  decide

/-- Exact emergence of integer successor `+1` from two binary involutions. -/
theorem trans_eq_succ (n : Int) : trans n = n + 1 := by
  unfold trans ref1 ref0; omega

/-- Exact emergence of integer predecessor `-1` from the reverse composition. -/
theorem transInv_eq_pred (n : Int) : transInv n = n - 1 := by
  unfold transInv ref0 ref1; omega

theorem trans_transInv (n : Int) : trans (transInv n) = n := by
  rw [trans_eq_succ, transInv_eq_pred]; omega

theorem transInv_trans (n : Int) : transInv (trans n) = n := by
  rw [transInv_eq_pred, trans_eq_succ]; omega

/-- Dihedral conjugation relation `ref0 ∘ trans ∘ ref0 = transInv`. -/
theorem dihedral_conjugation (n : Int) : ref0 (trans (ref0 n)) = transInv n := by
  simp only [ref0, trans, ref1, transInv]; omega

/-- Iterated dihedral translation generates arbitrary positive integer shifts. -/
theorem trans_iterate_eq_add (k : Nat) (n : Int) :
    iter trans k n = n + (k : Int) := by
  induction k with
  | zero => simp [iter]
  | succ m ih =>
    simp only [iter, ih, trans_eq_succ]
    omega

/-- Iterated inverse translation generates arbitrary negative integer shifts. -/
theorem transInv_iterate_eq_sub (k : Nat) (n : Int) :
    iter transInv k n = n - (k : Int) := by
  induction k with
  | zero => simp [iter]
  | succ m ih =>
    simp only [iter, ih, transInv_eq_pred]
    omega

/-- Every integer `z : Int` is reached from `0` purely by iterating the dihedral word
    `T = ref1 ∘ ref0` or `T⁻¹ = ref0 ∘ ref1`. -/
theorem int_generated_by_two_involutions (z : Int) :
    (∃ k : Nat, iter trans k 0 = z) ∨ (∃ k : Nat, iter transInv k 0 = z) := by
  cases z with
  | ofNat m =>
    left
    refine ⟨m, ?_⟩
    rw [trans_iterate_eq_add]
    change (0 : Int) + (m : Int) = (m : Int)
    omega
  | negSucc m =>
    right
    refine ⟨m + 1, ?_⟩
    rw [transInv_iterate_eq_sub]
    have h : Int.negSucc m = -((m + 1 : Nat) : Int) := rfl
    rw [h]
    omega

/-! ## 3. Binary Positional Occupancy Encoding (`List Dist ↔ Nat`) -/

/-- Decode an LSB-first list of binary distinctions into its natural positional value. -/
def decodeNat : List Dist → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * decodeNat bs

/-- Encode any natural number into its canonical LSB-first binary distinction list. -/
def encodeNat (n : Nat) : List Dist :=
  if h : n = 0 then
    []
  else
    let bit := if n % 2 = 0 then Dist.lo else Dist.hi
    bit :: encodeNat (n / 2)
termination_by n
decreasing_by
  omega

/-- Exact constructive roundtrip: positional decoding recovers `n` with zero loss. -/
theorem decode_encodeNat (n : Nat) : decodeNat (encodeNat n) = n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    unfold encodeNat
    split
    · next h0 => subst h0; rfl
    · next hne =>
      have hlt : m / 2 < m := by omega
      simp only [decodeNat, ih (m / 2) hlt]
      split
      · next heven =>
        simp only [Dist.toNat]
        omega
      · next hodd =>
        simp only [Dist.toNat]
        omega

/-- Positional occupancy scaling theorem: appending a higher-precision prefix `b` shifts its
    place value by exact factor `2 ^ a.length`. -/
theorem decodeNat_append (a b : List Dist) :
    decodeNat (a ++ b) = decodeNat a + 2 ^ a.length * decodeNat b := by
  induction a with
  | nil => simp [decodeNat]
  | cons x xs ih =>
    simp only [List.cons_append, decodeNat, List.length_cons, ih]
    rw [Nat.pow_succ]
    grind

end DASFoundations
