import FifteenHearGroup

/-!
给出仅用实际加点并读取亮灭的决策树。允许按答案继续选题时，最坏十二问恰好达到下界。
-/
namespace Xinghan.Marked.Listen.Hear

open Q DASFoundations

variable {q x y : State} {r i j k t u : P}
open Tree
variable {s : Rule}

def ideal := scan .z (scan .a (scan .b finalSet))

theorem all_shut (u : dark .z x) (v : dark .a x) (w : dark .b x) : Shut x := by
  cases h : x.total with
  | z => exact shut h.symm u.1 u.2
  | a => exact shut h.symm v.1 v.2
  | b => exact shut h.symm w.1 w.2

theorem identified : Good ideal := by
  intro x y e
  unfold ideal at e
  rcases scan_reads e with h|⟨u,p,e⟩
  · exact h
  rcases scan_reads e with h|⟨v,q,e⟩
  · exact h
  rcases scan_reads e with h|⟨w,t,e⟩
  · exact h
  exact final_reads (all_shut u v w) (all_shut p q t) e

theorem scan_depth (r : P) (s : Rule) : depth (scan r s)=max (depth s) 6 + 2 := by
  simp only [scan,depth,Bool.false_or,Bool.true_or,ite_true,Bool.false_eq_true,ite_false]
  have a : depth (series (sixMore r))=6 := rfl
  rw [a]
  omega

theorem ideal_depth : depth ideal=12 := by
  rw [ideal,scan_depth,scan_depth,scan_depth]
  rfl

def real := translate make ideal

theorem optimum : Exact real ∧ depth real=12 ∧ (∀ p : Physical,Exact p → depth real≤depth p) := by
  have a : depth real=12 := (same_depth make ideal).trans ideal_depth
  exact ⟨to_real identified,a,fun _ h => a.symm ▸ lower h⟩

end Xinghan.Marked.Listen.Hear
