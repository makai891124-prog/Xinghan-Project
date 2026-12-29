import FifteenSelectorStraight

/-!
不含斜走的亮灯记录始终可以识别。第一次可能出现含斜走的亮灯，至少要绕一整圈，并且把斜走和直走的数量差补成四的倍数。
-/
namespace Xinghan.Marked.Selector

open Recall
variable {p q r n k l i a b : Nat} {w v t u : History} {x y : Bool}

/-- First possible home involving at least one slant. -/
def first (n : Nat) := n+n%4

theorem lower (h : 3≤n) (b : Home n w) (l : w.length<first n) : sl w=0 := by
  obtain ⟨a,u⟩ := Prod.mk.injEq .. |>.mp b
  change sl w%n=0 at a
  change (sl w+3*st w)%4=0 at u
  have t := counts w
  unfold first at l
  by_cases s : sl w<n
  · rwa [Nat.mod_eq_of_lt s] at a
  rw [Nat.mod_eq_sub_mod (by omega : n≤sl w),Nat.mod_eq_of_lt (by omega : sl w-n<n)] at a
  have s : sl w=n := by omega
  rw [s] at u t ⊢
  have k : st w<4 := by omega
  have g : n%4=st w := by omega
  omega

theorem lamp (h : 3≤n) (d : p<q) (l : w.length<first n)
    (t : record p q r w=record p q r v) : Home n w ↔ Home n v := by
  have z := congrArg List.length t
  rw [record_len,record_len] at z
  constructor
  · intro a
    rwa [← clean d (lower h a l) t]
  intro b
  have f := clean d (lower h b (by omega)) t.symm
  rwa [←f]

def Failure (n p q r k : Nat) :=
  ∃ w v, w.length=k ∧ v.length=k ∧ record p q r w=record p q r v ∧
    Home n w ∧ ¬Home n v

end Xinghan.Marked.Selector
