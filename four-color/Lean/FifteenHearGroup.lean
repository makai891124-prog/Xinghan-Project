import FifteenHearFour

/-!
按总余数分三组。各问两题。首次出现亮灯就留在本组，再问六题。若六题全灭，最多再用两次对组的提问选中真组。
-/
namespace Xinghan.Marked.Listen.Hear

open Q DASFoundations

variable {q x y : State} {r i j k t u : P}
open Tree
variable {s : Rule}

def finalPair : Rule :=
  fork (bar .a .b) fun g => if g then lastFour .a else lastFour .b

def finalSet : Rule :=
  fork (bar .z .b) fun g => if g then lastFour .z else finalPair

theorem pair_reads (a : P.z≠x.total) (b : P.z≠y.total) (hx : Shut x) (hy : Shut y)
    (e : see x finalPair=see y finalPair) : x=y := by
  rw [finalPair] at e
  obtain ⟨u,t⟩ := first e
  rw [tell hx,tell hy] at u
  rw [tell hx] at t
  by_cases h : P.a=x.total
  · have g : P.a=y.total := of_decide_eq_true (u.symm.trans (decide_eq_true h))
    rw [decide_eq_true h] at t
    exact finish_four h g hx hy t
  have w : P.a≠y.total := by simp [h] at u; exact u
  have last (i : P) (l : P.z≠i) (r : P.a≠i) : P.b=i := by
    revert l r; cases i <;> decide
  rw [decide_eq_false h] at t
  exact finish_four (last _ a h) (last _ b w) hx hy t

theorem final_reads (hx : Shut x) (hy : Shut y) (e : see x finalSet=see y finalSet) : x=y := by
  rw [finalSet] at e
  obtain ⟨u,t⟩ := first e
  rw [tell hx,tell hy] at u
  rw [tell hx] at t
  by_cases h : P.z=x.total
  · have g : P.z=y.total := of_decide_eq_true (u.symm.trans (decide_eq_true h))
    rw [decide_eq_true h] at t
    exact finish_four h g hx hy t
  have w : P.z≠y.total := by simp [h] at u; exact u
  rw [decide_eq_false h] at t
  exact pair_reads h w hx hy t

def dark (r : P) (x : State) := lamp (bar r .z) x=false ∧ lamp (bar r .a) x=false

def scan (r : P) (tail : Rule) : Rule :=
  fork (bar r .z) fun c =>
  fork (bar r .a) fun d =>
    if c || d then series (sixMore r) else tail

theorem scan_reads (e : see x (scan r s)=see y (scan r s)) :
    x=y ∨ (dark r x ∧ dark r y ∧ see x s=see y s) := by
  rw [scan] at e
  obtain ⟨u,t⟩ := first e
  obtain ⟨v,k⟩ := first t
  split at k
  next h =>
    left
    have z (a : State) (m : (lamp (bar r .z) a || lamp (bar r .a) a)=true) : r=a.total := by
      rcases Bool.or_eq_true_iff.mp m with t|t <;> exact bright t
    exact all_eight (z x h) (z y (by rwa [← u,← v])) u v k
  next h =>
    have d : dark r x := by simp [dark] at h ⊢; exact h
    exact .inr ⟨d,by unfold dark; rw [← u,← v]; exact d,k⟩

end Xinghan.Marked.Listen.Hear
