import Std

/-! Direction symbols, histograms, independent pairs and their projections.
No magnitude in the base alphabet. The integer decoding is a chosen model. -/
namespace Directional
inductive Sign where
  | pos | neg
  deriving Repr, DecidableEq

def reverse : Sign → Sign | .pos => .neg | .neg => .pos
theorem free_reverse (s : Sign) : reverse (reverse s) = s ∧ reverse s ≠ s := by
  cases s <;> decide

theorem involution_collision {X : Type} (σ : X → X) (h : ∀ x, σ (σ x) = x)
    (m : Nat → X) (step : ∀ k, m (k+1) = σ (m k)) :
    (∀ k, m (k+2) = m k) ∧ ¬Function.Injective m := by
  have hp (k : Nat) : m (k+2) = m k := by rw [step,step,h]
  exact ⟨hp,fun inj => (by decide : 2 ≠ (0 : Nat)) (inj (hp 0))⟩

theorem reflections (x : Int) :
    -(-x) = x ∧ 1-(1-x) = x ∧ 1-(-x) = x+1 ∧ 1-(-x) ≠ -(1-x) := by omega

/-- Number of positive and negative occurrences. -/
abbrev Counts := Nat × Nat

def tally : List Sign → Counts
  | [] => (0,0)
  | .pos :: w => ((tally w).1 + 1, (tally w).2)
  | .neg :: w => ((tally w).1, (tally w).2 + 1)

def appendC (a b : Counts) : Counts := (a.1+b.1, a.2+b.2)
def pairC (a b : Counts) : Counts := (a.1*b.1+a.2*b.2, a.1*b.2+a.2*b.1)
def value (a : Counts) : Int := (a.1 : Int) - a.2
def mass (a : Counts) : Nat := a.1 + a.2

theorem tally_append (u v : List Sign) :
    tally (u ++ v) = appendC (tally u) (tally v) := by
  induction u with
  | nil => simp [tally, appendC]
  | cons s u ih =>
    cases s <;> simp [tally, ih, appendC] <;> omega

theorem tally_mass (u : List Sign) : mass (tally u) = u.length := by
  induction u with
  | nil => rfl
  | cons s u ih =>
    unfold mass at ih
    cases s <;> simp [tally, mass] <;> omega

theorem value_add (a b : Counts) : value (appendC a b) = value a + value b := by
  simp [appendC, value]; omega

theorem value_mul (a b : Counts) : value (pairC a b) = value a * value b := by
  simp [pairC, value, Int.sub_mul, Int.mul_sub]; omega

theorem mass_mul (a b : Counts) : mass (pairC a b) = mass a * mass b := by
  simp [pairC, mass, Nat.add_mul, Nat.mul_add]; omega

theorem merge_iff (a b : Counts) : value a = value b ↔ a.1+b.2 = b.1+a.2 := by
  unfold value; omega

theorem complete_counts (a b : Counts) :
    (value a = value b ∧ mass a = mass b) ↔ a = b := by
  rcases a with ⟨p,n⟩
  rcases b with ⟨q,m⟩
  simp [value, mass]; omega

theorem lost_order :
    ([Sign.pos,Sign.neg] ≠ [Sign.neg,Sign.pos]) ∧
    tally [.pos,.neg] = tally [.neg,.pos] := by decide

/-- A calibrated repetition law forces the natural-number product. -/
theorem repetition (f : Nat → Nat → Nat)
    (hz : ∀ n, f 0 n = 0) (hs : ∀ m n, f (m+1) n = f m n + n) (m n : Nat) :
    f m n = m*n := by
  induction m with
  | zero => rw [hz, Nat.zero_mul]
  | succ m ih => rw [hs, ih, Nat.succ_mul]

/-- Coarse-graining the direction of a net makes addition ambiguous. -/
theorem no_abs_add :
    ¬∃ f : Nat → Nat → Nat, ∀ x y : Int, f x.natAbs y.natAbs = (x+y).natAbs := by
  rintro ⟨f,h⟩
  have a : f 1 1 = 2 := h 1 1
  have b : f 1 1 = 0 := by simpa using h 1 (-1)
  omega

theorem abs_mul (x y : Int) : (x*y).natAbs = x.natAbs * y.natAbs := Int.natAbs_mul x y

/-- Positive integer powers: reduction and depth are different readings. -/
theorem depth (p m n : Nat) (hp : 1 < p) (hmn : m < n) :
    p^(m+1) % p = 0 ∧ p^(n+1) % p = 0 ∧ p^(m+1) < p^(n+1) := by
  refine ⟨?_,?_,Nat.pow_lt_pow_right hp (Nat.succ_lt_succ hmn)⟩ <;>
    rw [Nat.pow_succ, Nat.mul_mod_left]

/-- A nontrivial equality test is not a single separated scalar product.
Only associativity, commutativity, and the zero and unit laws are used. -/
theorem no_separated_test {K : Type} [Mul K] [Zero K] [One K]
    (assoc : ∀ a b c : K, a*b*c = a*(b*c))
    (comm : ∀ a b : K, a*b = b*a)
    (unit : (1:K)*1 = 1) (zero : (0:K)*0 = 0) (nz : (1:K) ≠ 0)
    (a b : Bool → K) :
    ¬∀ i j, a i * b j = if i = j then 1 else 0 := by
  intro h
  have e : a false * b false * (a true * b true) =
      a false * b true * (a true * b false) := by
    rw [assoc, assoc (a false) (b true), comm (b false) (a true * b true),
      ← assoc (b true) (a true), comm (b true) (a true), assoc (a true)]
  simp [h, unit, zero, nz] at e

end Directional

