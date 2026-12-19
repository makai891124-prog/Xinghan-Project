import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Xinghan.ExceptionalPhase

open Finset

/-- q = 2^a · 3^b · D. The two flags denote a=3 and b=1.
Here n is the quotient by 4D. -/
def missingTwo (two : Bool) (n : ℕ) : Prop := two = true ∧ ¬ 2 ∣ n
def missingThree (three : Bool) (n : ℕ) : Prop := three = true ∧ ¬ 3 ∣ n

/-- The local GRH eliminates the case with no missing factor.
The last test encodes the negative obstruction sign. -/
def allowed (two three negative : Bool) (n : ℕ) : Prop :=
  (missingTwo two n ∨ missingThree three n) ∧
  (if negative then (missingTwo two n ↔ missingThree three n)
   else ¬ (missingTwo two n ↔ missingThree three n))

theorem extract_quotient {D m : ℕ}
    (hc : Nat.Coprime D 24) (hd : D ∣ 6*(4*m)) : D ∣ m := by
  exact hc.dvd_of_dvd_mul_left (by simpa only [show 6*(4*m)=24*m by ring] using hd)

theorem normalize_missing {D n a : ℕ} (three : Bool) (hd : 0 < D)
    (ha : a = 0 ∨ a = 2 ∨ a = 3) :
    (D * (2^a * (if three then 3 else 1)) ∣ 4*D*n) ↔
      (¬ missingTwo (a == 3) n ∧ ¬ missingThree three n) := by
  rw [show 4*D*n=D*(4*n) by ring, Nat.mul_dvd_mul_iff_left hd]
  rcases ha with ha | ha | ha <;> subst a <;> cases three <;>
    simp [missingTwo, missingThree] <;> omega

theorem residue_table (two three negative : Bool) (n : ℕ) :
    allowed two three negative n ↔
      (match two, three, negative with
       | true, false, false => n % 6 = 1 ∨ n % 6 = 3 ∨ n % 6 = 5
       | false, true, false => n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 4 ∨ n % 6 = 5
       | true, true, false => n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4
       | true, true, true => n % 6 = 1 ∨ n % 6 = 5
       | _, _, _ => False) := by
  cases two <;> cases three <;> cases negative <;>
    simp [allowed, missingTwo, missingThree] <;> omega

theorem period (two three negative : Bool) (n : ℕ) :
    allowed two three negative (n+6) ↔ allowed two three negative n := by
  rw [residue_table, residue_table]
  simp

theorem spacing (D m n : ℕ) (h : m < n) :
    4*D*m + 4*D ≤ 4*D*n := by
  calc
    _ = 4*D*(m+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem double_spacing (D m n : ℕ) (h : m < n)
    (u : allowed true true true m) (v : allowed true true true n) :
    4*D*m + 8*D ≤ 4*D*n := by
  rw [residue_table] at u v
  have g : m+2 ≤ n := by omega
  calc
    _ = 4*D*(m+2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ g

theorem central_overlap {a b c h e : ℝ}
    (h1 : h/4-e ≤ a) (h2 : b ≤ h/6+e) (cut : a ≤ b+c) :
    h/12-2*e ≤ c := by linarith

variable {ι : Type*}

/-- A rare positive test uses only one power of its density. -/
theorem sparse_test (I : Finset ι) (w y : ι → ℝ) (u b l : ℝ)
    (hu : 0 < u) (hb : 0 ≤ b)
    (hm : ∑ i ∈ I, (w i)^2 ≤ u*l)
    (hs : u*b ≤ -∑ i ∈ I, w i * y i) :
    u*b^2 ≤ l*∑ i ∈ I, (y i)^2 := by
  have c := sum_mul_sq_le_sq_mul_sq I w y
  have s := pow_le_pow_left₀ (mul_nonneg hu.le hb) hs 2
  rw [neg_sq] at s
  have t := (s.trans c).trans
    (mul_le_mul_of_nonneg_right hm (sum_nonneg (fun i _ => sq_nonneg (y i))))
  apply le_of_mul_le_mul_left _ hu
  calc
    u*(u*b^2) = (u*b)^2 := by ring
    _ ≤ _ := t
    _ = _ := by ring

/-- Balance a progression of step r against a power of the exceptional density. -/
theorem tradeoff (k : ℕ) (J r P : ℝ)
    (hr : 0 ≤ r) (hj : r ≤ J) (h : P^2 ≤ J^2*r^k) :
    P^2 ≤ J^(k+2) := by
  calc
    _ ≤ _ := h
    _ ≤ J^2*J^k := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr hj k) (sq_nonneg J)
    _ = _ := by rw [pow_add,mul_comm]

/-- A low off-diagonal level can be removed before counting high shifts. -/
theorem remove_background {D O B H M Z : ℝ}
    (h : D ≤ O+B+H) (doff : O ≤ D/4) (boff : B ≤ D/4)
    (cap : H ≤ M*Z) : D/2 ≤ M*Z := by
  linarith

end Xinghan.ExceptionalPhase

#print axioms Xinghan.ExceptionalPhase.extract_quotient
#print axioms Xinghan.ExceptionalPhase.normalize_missing
#print axioms Xinghan.ExceptionalPhase.residue_table
#print axioms Xinghan.ExceptionalPhase.period
#print axioms Xinghan.ExceptionalPhase.spacing
#print axioms Xinghan.ExceptionalPhase.double_spacing
#print axioms Xinghan.ExceptionalPhase.central_overlap
#print axioms Xinghan.ExceptionalPhase.sparse_test
#print axioms Xinghan.ExceptionalPhase.tradeoff
#print axioms Xinghan.ExceptionalPhase.remove_background
