import FifteenCutBudget

/-!
两列试件的拼接给出九阶单位矩阵。允许对任意多个片段的回答作异或时，九个位不能再减。
-/
namespace Xinghan.Marked.Cut

open Wheel

/-- A test reads one bit. An ensemble means a formal sum in characteristic two. -/
def answer (s t : Strip) := decide (solo (s++t)=1)

def sum {α : Type} : List α → (α → Bool) → Bool
  | [],_ => false
  | x::s,f => f x ^^ sum s f

def combined (b : List Strip) (q : Strip) := sum b (fun s => answer s q)

def entry (i j : Nat) (s : Strip) := decide (flow s i=some j)
def table (b : List Strip) (i j : Nat) := sum b (entry i j)

theorem ask {i j : Nat} (a : i≤2) (b : j≤2) (s : Strip) :
    answer s (pin j i)=entry i j s := by
  apply Bool.eq_iff_iff.mpr
  rw [answer,entry,decide_eq_true_eq,decide_eq_true_eq,query a b]

theorem extract {i j} (a : i≤2) (b : j≤2) (s : List Strip) :
    combined s (pin j i)=table s i j := by
  have h : (fun t => answer t (pin j i))=entry i j := funext (ask a b)
  rw [combined,table,h]

theorem corners {u v i j : Nat} (a : i≤2) (b : j≤2) (c : u≤2) (d : v≤2) :
    answer (pin u v) (pin j i)=decide (i=u ∧ j=v) := by
  rw [ask a b,entry,unit c d a]
  by_cases k : i=u <;> simp [k,eq_comm]

def gate (m : Nat) := pin (m/3) (m%3)
def test (m : Nat) := pin (m%3) (m/3)

theorem diagonal {i j} (a : i<9) (b : j<9) : answer (gate i) (test j) = decide (i=j) := by
  rw [gate,test,corners (by omega) (by omega) (by omega) (by omega)]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  omega

def formalSum (v : Nat) : Nat → List Strip
  | 0 => []
  | n+1 => if v.testBit n then gate n::formalSum v n else formalSum v n

theorem formal_value (v n i : Nat) (a : n≤9) (b : i<9) :
    combined (formalSum v n) (test i) = (decide (i<n) && v.testBit i) := by
  induction n with
  | zero => simp [formalSum,combined,sum]
  | succ n ih =>
    specialize ih (by omega)
    unfold combined at *
    rw [formalSum]
    split
    next h =>
      rw [sum,diagonal (by omega) b,ih]
      rcases Nat.lt_trichotomy n i with r|r|r
      · simp [Nat.ne_of_lt r,show ¬i<n from by omega,show ¬i<n+1 from by omega]
      · subst i;simp [h]
      simp [Nat.ne_of_gt r,r,Nat.lt_succ_of_lt r]
    next h =>
      rw [ih]
      by_cases t : i=n
      · subst i;simp [h]
      simp [show i<n+1 ↔ i<n by omega]

theorem nine_bits (b : Nat) (f : List Strip → Nat) (size : ∀ s, f s<2^b)
    (faith : ∀ s t, f s=f t → ∀ q : Strip, q.length=2 → combined s q=combined t q) : 9≤b := by
  have e : 2^9≤2^b := by
    apply bits_bound (fun i => f (formalSum i 9)) (fun _ _ => size _)
    intro i hi j hj s
    apply Nat.eq_of_testBit_eq
    intro l
    rw [← Nat.mod_eq_of_lt hi,← Nat.mod_eq_of_lt hj,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases w : l<9
    · rw [←formal_value i 9 l (by decide) w,←formal_value j 9 l (by decide) w]
      exact faith _ _ s _ (pin_size ..)
    simp [w]
  by_cases l : b≤8
  · have g : 2^b≤2^8 := Nat.pow_le_pow_right (by decide) l
    omega
  omega

end Xinghan.Marked.Cut
