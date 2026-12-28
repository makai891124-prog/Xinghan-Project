import FifteenSpanTrace

/-!
每一节只改另一侧的操作。物理边 2、5、0 用于输入，4、6、9 带到下一层。按相反环序接入，保留同一组三个标号。
-/
namespace Xinghan.Marked.Contact.Span
open Q

abbrev Pin := Fin 15

/-- Two joint reductions of the same polygonal block; only two axes survive
    and both are actual edges in the entry triangle. -/
def codes (b : Bool) : List Nat :=
  if b then [2,3,1,1,1,3,3,1,2,2,1,3,3,2,2] else [2,3,1,1,1,3,3,3,2,2,3,1,1,2,2]

def motor (b : Bool) : List Nat :=
  if b then [1,3,3,2,1,3,2,1,1,3,2,2] else [1,3,1,2,3,1,3,2,2,1,3,2]

def mask (b : Bool) (e : Pin) := (codes b)[e.val]'(by
  have h : (codes b).length=15 := by cases b <;> rfl
  rw [h]
  exact e.isLt)

/-- Map (2,0,5) to (4,8,0) on the first block. This is the reversed cyclic order.
    Square the three local values. -/
def label (b : Bool) (e : Pin) :=
  let m := mask b e
  let z := linear m 0 0
  z*z

def moved (i : Slot) : Pin :=
  ([1,3,4,6,7,8,9,10,11,12,13,14] : List Pin)[i.val]'i.isLt

def output (b : Bool) (i : Slot) : Q := label b (moved i)

/-- The constant weights pass unchanged through the block. -/
theorem transparent (b : Bool) : product 0 0 (motor b)=1 := by cases b <;> decide

theorem matching (b : Bool) :
    (label b 2,label b 5,label b 0)=(1,α₁,α₂) ∧
    (label b 4,label b 6,label b 9)=(1,α₁,α₂) := by
  cases b <;> decide

theorem changed (i : Slot) :
    output false i ≠ output true i ↔ i=4 ∨ i=7 ∨ i=8 ∨ i=9 := by
  revert i
  decide

theorem no_dark (b : Bool) (i : Slot) : output b i ≠ 0 := by
  revert b i
  decide

def factor (w : List Bool) : Q :=
  w.foldr (fun y m => let h := product 0 0 (motor y); (h*h)*m) 1

theorem any_length (w : List Bool) : factor w=1 := by
  induction w with
  | nil => rfl
  | cons b l ih =>
    change product 0 0 (motor b) * product 0 0 (motor b) * factor l=1
    rw [transparent,ih]; rfl

end Xinghan.Marked.Contact.Span
