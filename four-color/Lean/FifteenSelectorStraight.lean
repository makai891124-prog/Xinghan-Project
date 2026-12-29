import FifteenSelectorGlobe

/-!
全直走的过去不会与任何别的过去混淆。第一次斜走的变化名次正好等于整个窗口长度，必被保留。
-/
namespace Xinghan.Marked.Selector

open Recall
variable {p q r n k l i a b : Nat} {w v t u : History} {x y : Bool}

theorem sl_eq (w : History) : sl w=0 ↔ w=List.replicate w.length false := by
  induction w with
  | nil => simp [sl]
  | cons x w ih =>
    unfold sl at *
    cases x <;> simp [List.replicate_succ,ih]

theorem flat (k : Nat) :
    jumps (List.replicate k false)=List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : jump false (List.replicate k false)=false := by cases k <;> rfl
    rw [List.replicate_succ,jumps,e,ih]

theorem straight_rank (r k : Nat) :
    rank r true (List.replicate k false) = width r (List.replicate k false) := by
  cases k with
  | zero => simp [rank,width,jump]
  | succ k =>
    rw [rank,show jump true (List.replicate (k+1) false)=true by rfl,
      lows,flat,List.take_replicate,width,List.length_replicate]
    simp
    omega

theorem flat_zero (d : p<q) (a : sl w=0) :
    ¬ambiguous p q r w := by
  rw [(sl_eq w).mp a]
  intro t
  have e := hidden.mp (equiv_all.mp t true)
  rw [straight_rank r] at e
  have u : 0<width r (List.replicate w.length false) := by unfold width;omega
  exact Nat.not_lt.mpr e (Nat.mul_lt_mul_of_pos_right d u)

theorem clean (d : p<q) (a : sl w=0)
    (c : record p q r w = record p q r v) : w = v := by
  induction w generalizing v with
  | nil => cases v <;> simp [record] at *
  | cons x w ih =>
    cases v with
    | nil => simp [record] at c
    | cons y v =>
      rw [record,record,List.cons.injEq] at c
      have f : sl w=0 := by
        unfold sl at *
        cases x <;> simp_all
      obtain ⟨e,g⟩ := c
      have h := ih f g
      rw [←h] at e ⊢
      rw [single (flat_zero d f) e]

end Xinghan.Marked.Selector
