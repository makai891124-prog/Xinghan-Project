import FifteenHearCapacity

/-!
取全灭回答走任意给定的步数。如果一棵树能认出所有输入，沿这条路径留下的输入数不能超过剩下的二叉树容量。允许提前停止。
-/
namespace Xinghan.Marked.Listen.Hear

open Q DASFoundations

variable {q x y : State} {r i j k t u : P}
open Tree
variable {s : Rule}

def distinguishes (p : Event) (s : Rule) :=
  ∀ x y, p x=true → p y=true → see x s=see y s → x=y

theorem sub {p : Event} {k : Bool → Rule} (h : distinguishes p (fork q k)) (z : Bool) :
    distinguishes (branch p q z) (k z) := by
  intro x y a b e
  simp only [branch,Bool.and_eq_true,decide_eq_true_eq] at a b
  apply h x y a.1 b.1
  simp only [see,logBits,a.2,b.2]
  exact congrArg (List.cons z) e

theorem capacity {n : Nat} {p : Event} (h : distinguishes p s) (d : depth s ≤ n) :
    cards p ≤ (2:Int)^n := by
  induction n generalizing s p with
  | zero =>
    cases s with
    | stop => exact lonely p fun x y a b => h x y a b rfl
    | fork q k => simp [depth] at d
  | succ n ih =>
    cases s with
    | stop =>
      have a := lonely p fun x y a b => h x y a b rfl
      have b (j : Nat) : (1:Int)≤2^j := by
        induction j with
        | zero => decide
        | succ j ih => rw [Int.pow_succ]; omega
      exact Int.le_trans a (b _)
    | fork q k =>
      rw [depth] at d
      have a := ih (sub h false) (by omega)
      have b := ih (sub h true) (by omega)
      rw [divided p q,Int.pow_succ]
      omega

def silent : List State → Event
  | [], _ => true
  | q::qs, x => (!lamp q x) && silent qs x

theorem cut {p : Event} (h : distinguishes p s) (n k : Nat) (d : depth s ≤ n+k) :
    ∃ l : List State, l.length≤k ∧ cards (fun x => p x && silent l x) ≤ (2:Int)^n := by
  induction k generalizing s p with
  | zero =>
    refine ⟨[],Nat.le_refl _,?_⟩
    simpa [silent] using capacity h (show depth s≤n by omega)
  | succ k ih =>
    cases s with
    | stop =>
      refine ⟨[],by simp,?_⟩
      simpa [silent] using capacity h (show depth (α:=State) stop≤n from Nat.zero_le _)
    | fork q f =>
      rw [depth] at d
      obtain ⟨l,t,a⟩ := ih (sub h false) (by omega)
      refine ⟨q::l,by simp; omega,?_⟩
      have eq : (fun x => p x && silent (q::l) x) =
          (fun x => branch p q false x && silent l x) := by
        funext x
        simp [silent,branch,Bool.and_assoc]
      rwa [eq]

end Xinghan.Marked.Listen.Hear
