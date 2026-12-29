import FifteenSelectorHide

/-!
当阈值足以让任何两个输入发生混淆时，可以只改动一步，随后所有共同未来的完整筛选记录都相同，但复原灯仍能给出相反答案。
-/
namespace Xinghan.Marked.Selector

open Recall
variable {p q r n k l i a b : Nat} {w v t u : History} {x y : Bool}

def Blind (p q r : Nat) (w v : History) :=
  ∀ t : History, record p q r (t++w)=record p q r (t++v)

def SingleChange (w v : History) :=
  ∃ t z : History, w=t++(false::z) ∧ v=t++(true::z)

theorem loss_persists (h : 0<n) (d : p<q) (e : ¬Safe p q r k) :
    ∃ w v : History, w.length≤k+(r+1) ∧ v.length=w.length ∧
      SingleChange w v ∧ Blind p q r w v ∧ ¬Same n w v := by
  obtain ⟨z,u,b⟩ := opening d e
  cases z with
  | nil => simp [ambiguous,width,lows,jumps] at b;omega
  | cons x w =>
    let t := List.replicate (r+1) x
    refine ⟨t++(false::x::w),t++(true::x::w),?_,by simp,⟨t,x::w,rfl,rfl⟩,obscure b,?_⟩
    · rw [List.length_append,List.length_cons,List.length_replicate];omega
    exact mt (cancellation h t).mp (distinguish h _)

theorem under_forever (h : 0<n) (d : p<q) :
    (∀ w v, Blind p q r w v → Same n w v) ↔ p*(r+1)<q := by
  constructor
  · intro f
    rw [←always h d]
    intro k
    apply (threshold h d).mpr
    apply Classical.byContradiction
    intro e
    obtain ⟨w,v,_,_,_,a,t⟩ := loss_persists h d e
    exact t (f w v a)
  intro g w v a
  have eq : record p q r w=record p q r v := a []
  have m := congrArg List.length eq
  rw [record_len,record_len] at m
  exact (always h d).mpr g w.length w v (Nat.le_refl _) (Nat.le_of_eq m.symm) eq

theorem split_now (h : 3≤n) {w v : History} (e : ¬Same n w v) :
    ∃ t : History, t.length≤n+1 ∧ ¬(Home n (t++w) ↔ Home n (t++v)) := by
  apply Classical.byContradiction
  intro m
  apply e
  apply enough (by omega)
  intro t a
  exact Classical.byContradiction (fun u => m ⟨t,a,u⟩)

end Xinghan.Marked.Selector
