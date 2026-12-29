import FifteenWheelRun

/-!
所有物理边上的点数都可变。圆盘同标签的两条边合计为 d，横档另计为 r。恰好一条回返等价于原始次数的非零读数。
-/
namespace Xinghan.Marked.Wheel

open Q
variable {α : Type}

def starts : Nat → List (Nat × Nat)
  | 0 => [(1,0),(0,1)]
  | 1 => [(2,0),(0,2)]
  | 2 => [(2,1),(1,2)]
  | _ => []

theorem all_starts {r u v : Nat} : (u,v)∈starts r ↔ legal r u v := by
  unfold legal
  match r with
  | 0 | 1 | 2 | _+3 => simp [starts];omega

def returns (s : List α) (a : α) (d r : α → Nat) :=
  (starts (r a)).filter (fun t => march d r s t.2 t.1)

theorem two_routes (s : List α) (a : α) (d r : α → Nat) :
    (returns s a d r).length≤2 := by
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  generalize r a=m
  match m with
  | 0 | 1 | 2 | _+3 => simp [starts]

theorem only_one (j : Nat) (f : Nat → Nat → Bool) :
    divide j (fun u v => bit (f u v)) =
    bit (decide (((starts j).filter (fun t => f t.1 t.2)).length=1)) := by
  match j with
  | 0 => cases h : f 1 0 <;> cases k : f 0 1 <;> simp [divide,starts,h,k] <;> rfl
  | 1 => cases h : f 2 0 <;> cases k : f 0 2 <;> simp [divide,starts,h,k] <;> rfl
  | 2 => cases h : f 2 1 <;> cases k : f 1 2 <;> simp [divide,starts,h,k] <;> rfl
  | _+3 => rfl

variable [DecidableEq α]
variable {x a : α} {s : List α} {d r : α → Nat}

theorem coefficient_returns (h : (x::s).Nodup) (e : (x::s).getLast?=some a) :
    coefficient (x::s) (allRows r x a s) d =
    bit (decide ((returns (x::s) a d r).length=1)) := by
  rw [allRows,split_block (List.mem_of_getLast? e) List.mem_cons_self]
  unfold returns
  rw [← only_one (r a) (fun u v => march d r (x::s) v u)]
  apply divide_same
  intro u v _
  rw [more_swap a x,sweep _ _ h e]

theorem arbitrary (h : (x::s).Nodup) (e : (x::s).getLast?=some a)
    (b : timesUsed (x::s) d+timesUsed (x::s) r=(x::s).length) :
    doubled (x::s) (allRows r x a s) d =
      bit (decide ((returns (x::s) a d r).length=1)) := by
  rw [closed_coefficient _ h _ (uses_rows e r) _ (by rw [degreeZero,rows_length e];omega),
      coefficient_returns h e]

theorem return_iff (h : (x::s).Nodup) (e : (x::s).getLast?=some a)
    (b : timesUsed (x::s) d+timesUsed (x::s) r=(x::s).length) :
    doubled (x::s) (allRows r x a s) d=1 ↔ (returns (x::s) a d r).length=1 := by
  rw [arbitrary h e b]
  simp [bit,Ne.symm one_nz]

end Xinghan.Marked.Wheel
