import FifteenBeltMinimum

/-!
固定构造实际有多少份共同记录。此处去掉点因子，按非零盘变量
的三种可能计整数，不把计数与特征二的求值混在一起。
-/

namespace Xinghan.Marked.Belt
open Q

abbrev SeedState := Nat → P

def countStates : Sheet → (SeedState → Nat) → SeedState → Nat
  | [], f, c => f c
  | x::s, f, c => countStates s (fun w =>
      f (put x .z w) + f (put x .a w) + f (put x .b w)) c

def unmarked : Nat → Stack
  | 0 => zips
  | n+1 => surround (n+4) [U,V] (unmarked n)

def testSector (b : Bool) (g u v : Q) :=
  if g ≠ 0 ∧ decide (u = v) = b then 1 else 0

def piece (b : Bool) (n : Nat) (c : SeedState) :=
  testSector b (gates (unmarked n) c) (wire U c) (wire V c)

def total (b : Bool) (n : Nat) := countStates (disks n) (piece b n) (fun _ => .z)

def weight (b : Bool) : Nat := if b then 2 else 1

theorem factor_count (s : Sheet) (f : SeedState → Nat) (c : SeedState) (m : Nat) :
    countStates s (fun w => f w * m) c = countStates s f c * m := by
  induction s generalizing f with
  | nil => rfl
  | cons i s ih =>
    rw [countStates,countStates,← ih]
    simp only [Nat.add_mul]

theorem count_pair (g u v : Q) (b : Bool) (x : g ≠ 0 → u ≠ 0 ∧ v ≠ 0) :
    let f := fun i => testSector b (g * ((exp i+u)*(exp i+v))) u v
    f .z + f .a + f .b = testSector b g u v * weight b := by
  rcases g with _|j
  · simp [show Q.dark = 0 from rfl,zero_mul,testSector]
  obtain ⟨a,d⟩ := x (exp_nz j)
  rcases u with _|i
  · exact False.elim (a rfl)
  rcases v with _|k
  · exact False.elim (d rfl)
  cases b <;> cases j <;> cases i <;> cases k <;> rfl

theorem no_mark (n : Nat) : used (disks n) (unmarked n) := by
  induction n with
  | zero =>
    have d : ∀ l ∈ zips, ∀ i ∈ l, i ∈ disks 0 := by decide
    exact d
  | succ n ih => exact surround_used ih (two_arms _)

theorem keeps_v (n : Nat) : V ∈ unmarked n := by
  induction n with
  | zero => decide
  | succ n ih => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ih)

theorem step_count (b : Bool) (n : Nat) (c : SeedState) :
    piece b (n+1) (put (n+4) .z c) + piece b (n+1) (put (n+4) .a c) +
    piece b (n+1) (put (n+4) .b c) = piece b n c * weight b := by
  have u : n+4 ∉ U := by simp [U]
  have v : n+4 ∉ V := by simp [V]
  have q : gates (unmarked n) c ≠ 0 → wire U c ≠ 0 ∧ wire V c ≠ 0 :=
    fun h => ⟨usable_live h (by simp [usable,U]),gate_member h (keeps_v _)⟩
  change testSector b _ _ _ + testSector b _ _ _ + testSector b _ _ _ = _
  simp only [unmarked,surround_show (fresh n) (no_mark n) (two_arms n),wire_off _ u,
    wire_off _ v,exposed,mul1]
  exact count_pair _ _ _ b q

theorem all_counts (b : Bool) (n : Nat) :
    total b n = (if b then 12 else 6) * weight b ^ n := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
    have h : total b (n+1) = total b n * weight b := by
      unfold total
      rw [disks,countStates,← factor_count]
      simp only [step_count]
    rw [h,ih,Nat.pow_succ,Nat.mul_assoc]

theorem rows_vs_readings (n : Nat) : total true n + total false n = 6*(2^(n+1)+1) := by
  rw [all_counts,all_counts]
  simp only [weight,ite_true,Bool.false_eq_true,ite_false,Nat.one_pow,Nat.pow_succ]
  omega

end Xinghan.Marked.Belt
