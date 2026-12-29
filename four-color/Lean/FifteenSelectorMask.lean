import FifteenSelectorThreshold

/-!
筛选器的下一次发送只依赖最近 r+1 个命令。若两段相同记录已有相同的这么长的末尾，所有共同未来仍给出同样的记录。
-/
namespace Xinghan.Marked.Selector

open Recall
variable {p q r n k l i a b : Nat} {w v t u : History} {x y : Bool}

theorem history_local (r : Nat) (w : History) :
    (jumps w).take r = (jumps (w.take (r+1))).take r := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih =>
    cases w with
    | nil => rfl
    | cons x w =>
      have e : jump x (w.take (r+1))=jump x w := by cases w <;> rfl
      rw [jumps,List.take_succ_cons,List.take_succ_cons,jumps,e,List.take_succ_cons]
      exact congrArg _ (ih w)

theorem past_local (a : r+1≤t.length) (x : Bool) (w : History) :
    showNow p q r x (t++w)=showNow p q r x t := by
  have e : (t++w).take (r+1)=t.take (r+1) := List.take_append_of_le_length a
  have j : jump x (t++w)=jump x t := by
    cases t with
    | nil => simp at a
    | cons => rfl
  have b : lows r (t++w)=lows r t := by
    rw [lows,lows,history_local r (t++w),e,←history_local r t]
  have g : width r (t++w)=width r t := by
    rw [width,width,List.length_append]
    omega
  rw [showNow,showNow,keep,keep,g,rank,rank,b,j]

theorem remains (a : r+1≤t.length)
    (b : record p q r (t++w)=record p q r (t++v)) (u : History) :
    record p q r (u++(t++w))=record p q r (u++(t++v)) := by
  induction u with
  | nil => exact b
  | cons x u ih =>
    rw [List.cons_append,List.cons_append,record,record,ih]
    have h : r+1≤(u++t).length := by rw [List.length_append]; omega
    congr 1
    rw [←List.append_assoc,←List.append_assoc,past_local h,past_local h]

theorem trim (s : History) : (s.take r).count false ≤ s.count false := by
  have h := congrArg (List.count false) (List.take_append_drop r s)
  rw [List.count_append] at h
  omega

theorem lows_change (h : jump x w=true) : lows r (x::w)≤lows r w := by
  unfold lows
  rw [jumps,h]
  cases r with
  | zero => simp
  | succ r =>
    have m := trim (r:=r) ((jumps w).take (r+1))
    simpa [List.take_take] using m

end Xinghan.Marked.Selector
