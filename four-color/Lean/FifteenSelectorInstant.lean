import FifteenSelectorRepair

/-!
公平计费方式是固定原先可见的记录，旁路只有一串不分格的位，不允许另发每步长度，也不能预读未来的公开记号。逐输入下界允许任意这样的即时编码。
-/
namespace Xinghan.Marked.Selector

open Recall
variable {p q r n k l i a b : Nat} {w v t u : History} {x y : Bool}

/-- After seeing the next public symbol, the receiver can tell the two possible
current states apart without inspecting any later public symbol. Padding stands
for an arbitrary following stream. No separate bit count is transmitted. -/
def Instant (n p q r : Nat) (g : Bool → History → History) :=
  ∀ (w : History) (x y : Bool) (u v : History),
    showNow p q r x w = showNow p q r y w →
    g x w ++ u = g y w ++ v → Same n (x::w) (y::w)

theorem works (n p q r : Nat) : Instant n p q r (extra p q r) := by
  intro w x y u v a b
  have z : x=y := by
    by_cases t : ambiguous p q r w
    · rw [extra,extra,ite_eq_left (required.mpr t),ite_eq_left (required.mpr t)] at b
      exact (List.cons.inj b).1
    exact single t a
  rw [z]
  exact observable rfl

theorem need_both (h : 0<n) {g : Bool → History → History} (c : Instant n p q r g)
    (b : ambiguous p q r w) : g x w ≠ [] := by
  intro m
  have a := equiv_all.mp b
  have z := c w x (!x) (g (!x) w) [] ((a x).trans (a _).symm)
    (by rw [m,List.nil_append,List.append_nil])
  have f := (branches h (w:=w) (v:=w) (observable rfl)).mp z
  cases x <;> contradiction

theorem best_step (h : 0<n) {g : Bool → History → History} (c : Instant n p q r g)
    (w : History) (x : Bool) : (extra p q r x w).length ≤ (g x w).length := by
  by_cases b : ambiguous p q r w
  · rw [extra,ite_eq_left (required.mpr b)]
    cases e : g x w with
    | nil => exact False.elim (need_both h c b e)
    | cons => simp
  rw [bare b]
  exact Nat.zero_le _

def bitsUsed (g : Bool → History → History) : History → Nat
  | [] => 0
  | x::w => bitsUsed g w+(g x w).length

theorem optimal_bits (h : 0<n) {g : Bool → History → History} (c : Instant n p q r g)
    (w : History) : (send p q r w).2.length ≤ bitsUsed g w := by
  induction w with
  | nil => exact Nat.le_refl 0
  | cons x w ih =>
    rw [bitsUsed]
    simp only [send,List.length_append]
    exact Nat.add_le_add ih (best_step h c w x)

end Xinghan.Marked.Selector
