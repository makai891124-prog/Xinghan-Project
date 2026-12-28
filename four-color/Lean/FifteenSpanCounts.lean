import FifteenSpanMatrix

/-!
先固定一个点，另一个点在整张网上移动。每一行能点亮的位置总数不变。每个选择只改变一个 12 × 4 的矩形及其对称部分。
-/
namespace Xinghan.Marked.Contact.Span
open Q

open Edge
variable {n : Nat}

def total36 (f : Core → Bool) := (List.ofFn f).count true
def total12 (f : Slot → Bool) := (List.ofFn f).count true
def totals (f : Edge n → Bool) : Nat :=
  total36 (fun c => f (central c)) +
  (List.ofFn (fun i : Fin n => total12 (fun h => f (next i h)))).sum

theorem blank : total12 (fun _ => false)=0 := by decide

theorem central_slots (e : Core) :
    total12 (fun k => j (core e) (constant (output false k))) =
    total12 (fun k => j (core e) (constant (output true k))) := by
  revert e
  decide

theorem outer_slots (k : Slot) :
    total36 (fun e => j (constant (output false k)) (core e)) =
    total36 (fun e => j (constant (output true k)) (core e)) := by
  revert k
  decide

theorem row_counts (w v : Word n) (e : Edge n) :
    totals (table w e) = totals (table v e) := by
  cases e with
  | central a =>
    have p (i : Fin n) :
        total12 (fun k => table w (central a) (next i k)) =
        total12 (fun k => table v (central a) (next i k)) := by
      simp only [table,cast]
      cases w i <;> cases v i <;> first | rfl | exact central_slots a | exact (central_slots a).symm
    simp only [totals,p,stable]
  | next i h =>
    have q (x y : Bool) :
        total36 (fun a => j (constant (output x h)) (core a)) =
        total36 (fun a => j (constant (output y h)) (core a)) := by
      cases x <;> cases y
      · rfl
      · exact outer_slots h
      · exact (outer_slots h).symm
      rfl
    simp only [totals,internal]
    exact congrArg (· + _) (q (w i) (v i))

def affected (c : Core) := j (core c) (constant 1) != j (core c) (constant α₁)
def active (h : Slot) : Bool := decide (h=4 ∨ h=7 ∨ h=8 ∨ h=9)

theorem sizes : total36 affected = 12 ∧ total12 active = 4 := by decide

theorem one_switch (a b : Bool) (c : Core) (h : Slot) :
    (j (core c) (constant (output a h)) != j (core c) (constant (output b h))) =
    ((a != b) && affected c && active h) := by
  by_cases eq : a=b
  · subst b; simp
  have step (x y : Bool) : (x != y) = (y != x) := by cases x <;> cases y <;> rfl
  have f (x : Pair) (z : Slot) :
      (j x (constant (output false z)) != j x (constant (output true z))) =
      ((j x (constant 1) != j x (constant α₁)) && active z) := by
    by_cases hv : output false z = output true z
    · have d : active z=false := by
        have e := fun t => (changed z).mpr t hv
        exact decide_eq_false e
      simp [hv,d]
    have ac : active z = true := decide_eq_true ((changed z).mp hv)
    rw [ac,Bool.and_true]
    rcases (changed z).mp hv with rfl|rfl|rfl|rfl
    · exact step (j x (constant α₁)) (j x (constant 1))
    · exact step (j x (constant α₁)) (j x (constant 1))
    · rfl
    rfl
  cases a <;> cases b
  · contradiction
  · exact f (core c) h
  · rw [step]
    exact f (core c) h
  contradiction

theorem cross (w v : Word n) (c : Core) (i : Fin n) (h : Slot) :
    (table w (central c) (next i h) != table v (central c) (next i h)) =
    ((w i != v i) && affected c && active h) := one_switch _ _ _ _

end Xinghan.Marked.Contact.Span
