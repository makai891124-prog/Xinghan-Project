import Corona

/-!
# 从一条给定路径验证一次真实分量交换
核验路径、边界闭合条件和换色结果。只用在固定图上，不搜索任何着色。
-/

namespace Xinghan.Corona

open Xinghan.Kempe (Link Two Walk switchAt)

def strand (c : V → Color) (a b : Color) (i : V) : List V → Bool
  | [] => c i == a || c i == b
  | j :: tail => (c i == a || c i == b) && decide (E i j) && strand c a b j tail

theorem strand_reach (c : V → Color) (a b : Color) (i : V) (xs : List V)
    (path : strand c a b i xs = true) :
    ∀ j ∈ i :: xs, Link E c a b i j := by
  induction xs generalizing i with
  | nil =>
    intro j hj
    have h := List.eq_of_mem_singleton hj
    subst j
    exact .start (by simpa [strand,Two] using path)
  | cons k xs ih =>
    simp only [strand,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at path
    have at_i : Link E c a b i i := .start path.1.1
    intro j hj
    rcases List.mem_cons.mp hj with rfl|rest
    · exact at_i
    · have tail := ih k path.2 j rest
      exact (at_i.step (.inl path.1.2) tail.begins).append tail

theorem exact_move (c : V → Color) (a b : Color) (i : V) (xs : List V) (d : V → Color)
    (path : strand c a b i xs = true)
    (closed : ∀ j k, j ∈ i :: xs → E j k → c k = a ∨ c k = b → k ∈ i :: xs)
    (colors : ∀ j, (if j ∈ i :: xs then Kempe.flip a b (c j) else c j) = d j) :
    switchAt E c a b i = d := by
  have reach := strand_reach c a b i xs path
  have full : Kempe.Closed E c a b (fun j => j ∈ i :: xs) :=
    ⟨fun {j} hj => (reach j hj).ends,fun {j k} hj e hk =>
      closed j k hj (e.elim id symm) hk⟩
  funext j
  unfold switchAt
  rw [← colors]
  split
  next h => exact Kempe.paint_in (reach j h)
  next h => exact Kempe.paint_out (fun e => h (full.follows (List.mem_cons_self ..) e))

def stage1 (i : V) : Color :=
  match i.val with
  | 2 | 5 | 8 | 11 => (false,false)
  | 1 | 7 | 9 | 15 => (false,true)
  | 0 | 3 | 10 | 13 => (true,false)
  | _ => (true,true)

theorem first_move : switchAt E initial (false,false) (true,false) 0 = stage1 := by
  apply exact_move _ _ _ _ [5,10,11]
  all_goals decide

end Xinghan.Corona
