import FifteenHearArrange

/-!
先问零组，再问二组，最后才问一组。全灭以后再比较零组和一组，尽量把贵的调节留给已经缩小的分支。
-/
namespace Xinghan.Marked.Listen.Hear

open Q DASFoundations

variable {q x y : State} {r i j k t u : P}
open Tree
variable {s : Rule}
variable {z : Bool}

def round (r : P) (tail : Rule) : Rule :=
  fork (bar r .z) fun c =>
  fork (bar r .b) fun d =>
    if c || d then series (fit r) else tail

def low := round .z (round .b (round .a threeFinal))

theorem round_reads (e : see x (round r s)=see y (round r s)) :
    x=y ∨ (silentPair r x ∧ silentPair r y ∧ see x s=see y s) := by
  rw [round] at e
  obtain ⟨u,t⟩ := first e
  obtain ⟨v,k⟩ := first t
  split at k
  next h =>
    left
    have z (a : State) (m : (lamp (bar r .z) a || lamp (bar r .b) a)=true) : r=a.total := by
      rcases Bool.or_eq_true_iff.mp m with t|t <;> exact bright t
    exact cheap_eight (z x h) (z y (by rwa [← u,← v])) u v k
  next h =>
    have d : silentPair r x := by simp [silentPair] at h ⊢; exact h
    exact .inr ⟨d,by unfold silentPair; rw [← u,← v]; exact d,k⟩

theorem all_late (u : silentPair .z x) (v : silentPair .b x) (w : silentPair .a x) : late x := by
  cases h : x.total with
  | z => exact pivot h.symm u
  | a => exact pivot h.symm w
  | b => exact pivot h.symm v

theorem economized : Good low := by
  intro x y e
  unfold low at e
  rcases round_reads e with h|⟨u,p,e⟩
  · exact h
  rcases round_reads e with h|⟨v,q,e⟩
  · exact h
  rcases round_reads e with h|⟨w,t,e⟩
  · exact h
  exact known (all_late u v w) (all_late p q t) e

theorem round_depth (r : P) (s : Rule) : depth (round r s)=max (depth s) 6 + 2 := by
  simp only [round,depth,Bool.false_or,Bool.true_or,ite_true,Bool.false_eq_true,ite_false]
  have a : depth (series (fit r))=6 := rfl
  rw [a]
  omega

theorem low_depth : depth low=12 := by
  rw [low,round_depth,round_depth,round_depth]
  rfl

end Xinghan.Marked.Listen.Hear
