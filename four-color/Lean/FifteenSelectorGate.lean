import FifteenRecallDepth

/-!
只保留二值变化名次超过门槛的步子，时刻也逐个保留。用整数比 p/q 消除浮点误差。比较当前步与窗口中严格更小的变化。
-/
namespace Xinghan.Marked.Selector

open Recall
variable {p q r n k l i a b : Nat} {w v t u : History} {x y : Bool}

/-- One channel. The first sample has jump zero. Newest position first. -/
def jump (x : Bool) (w : History) := x != w.headD x

def jumps : History → History
  | [] => []
  | x::w => jump x w :: jumps w

/-- r is the number of preceding positions. The window also includes self. -/
def width (r : Nat) (w : History) := min (r+1) (w.length+1)
def lows (r : Nat) (w : History) := ((jumps w).take r).count false

def rank (r : Nat) (x : Bool) (w : History) :=
  1 + if jump x w then lows r w else 0

def keep (p q r : Nat) (x : Bool) (w : History) :=
  decide (p*width r w < q*rank r x w)

def showNow (p q r : Nat) (x : Bool) (w : History) : Option Bool :=
  if keep p q r x w then some x else none

def record (p q r : Nat) : History → List (Option Bool)
  | [] => []
  | x::w => showNow p q r x w :: record p q r w

theorem jump_len (w : History) : (jumps w).length=w.length := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [jumps,List.length_cons,ih,List.length_cons]

theorem record_len (p q r : Nat) (w : History) :
    (record p q r w).length=w.length := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [record,List.length_cons,ih,List.length_cons]

theorem prefix_stable (p q r : Nat) (t w : History) :
    (record p q r (t++w)).drop t.length=record p q r w := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    rw [List.cons_append,record,List.length_cons,List.drop_succ_cons,ih]

theorem rank_exact (r : Nat) (x : Bool) (w : History) :
    rank r x w=1+
       (((jumps (x::w)).take (r+1)).filter (fun z => decide (z<jump x w))).length := by
  rw [rank,jumps,List.take_succ_cons]
  unfold lows
  cases jump x w
  · have t (x : Bool) : ¬x<false := by cases x <;> decide
    simp [t]
  simp only [List.filter_cons]
  generalize (List.take r (jumps w))=s
  have a : (List.filter (fun z => decide (z<true)) s).length=s.count false := by
    induction s with
    | nil => rfl
    | cons u s ih => cases u <;> simp [show false<true by decide,ih]
  simp [a]

theorem pos (u : w≠[]) : 0<(jumps w).count false := by
  rw [List.count_pos_iff]
  induction w with
  | nil => exact False.elim (u rfl)
  | cons x w ih =>
    rw [jumps,List.mem_cons]
    by_cases y : w=[]
    · left; rw [y]; simp [jump]
    exact .inr (ih y)

end Xinghan.Marked.Selector
