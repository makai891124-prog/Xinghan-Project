import FifteenSelectorInstant

/-!
给定宽度 r+1 与最大字长 k。在初始变化的零仍在窗口时，跳变的最小名次是 2。该零离开后，最小名次可降为 1。
-/
namespace Xinghan.Marked.Selector

open Recall
variable {p q r n k l i a b : Nat} {w v t u : History} {x y : Bool}

/-- k is an upper bound on the number of commands. -/
def Safe (p q r k : Nat) :=
  p * min (r+1) k < 2*q ∧ (k≤r+1 ∨ p*(r+1)<q)

def Separates (n p q r k : Nat) :=
  ∀ w v : History, w.length≤k → v.length≤k →
    record p q r w=record p q r v → Same n w v

theorem first_zero (a : w≠[]) (b : w.length≤r) : 1≤lows r w := by
  rw [lows,List.take_of_length_le (by rwa [jump_len])]
  exact pos a

theorem reliable (d : p<q) (e : Safe p q r k)
    (a : w.length<k) : ¬ambiguous p q r w := by
  intro b
  unfold ambiguous width at b
  obtain ⟨e,f⟩ := e
  by_cases z : w=[]
  · rw [z] at b
    simp [lows,jumps] at b
    omega
  by_cases g : w.length≤r
  · have u : min (r+1) (w.length+1)≤min (r+1) k := by omega
    have v := Nat.mul_le_mul_left p u
    have u : 2≤1+lows r w := by have := first_zero z g; omega
    have t := Nat.mul_le_mul_left q u
    rw [Nat.mul_comm q 2] at t
    omega
  have m := Nat.mul_le_mul_left q (show 1≤1+lows r w by omega)
  rw [Nat.mul_one] at m
  have j := Nat.mul_le_mul_left p (Nat.min_le_left (r+1) (w.length+1))
  omega

theorem faithful (d : p<q) (e : Safe p q r k) (a : w.length≤k)
    (t : record p q r w=record p q r v) : w=v := by
  induction w generalizing v with
  | nil => cases v <;> simp [record] at *
  | cons x w ih =>
    cases v with
    | nil => simp [record] at t
    | cons y v =>
      rw [record,record,List.cons.injEq] at t
      rw [List.length_cons] at a
      obtain ⟨u,h⟩ := t
      have b := ih (by omega) h
      rw [←b] at u ⊢
      rw [single (reliable d e (by omega)) u]

theorem quiet (d : p<q) (e : Safe p q r k) (a : w.length≤k) :
    (send p q r w).2=[] := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.length_cons] at a
    have z := bare (w:=w) (reliable d e (by omega)) x
    simp only [send,z,ih (by omega),List.append_nil]

end Xinghan.Marked.Selector
