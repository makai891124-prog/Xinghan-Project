import FifteenHearPorts

/-!
对显式造出的树按节点相加、分支取最大值。十二问和二十四个新增点可以同时做到。这里的最少性只断言问数。
-/
namespace Xinghan.Marked.Listen.Hear

open Q DASFoundations

variable {q x y : State} {r i j k t u : P}
open Tree
variable {s : Rule}
variable {z : Bool}

def worst {α : Type} (pay : α → Nat) : Tree α → Nat
  | stop => 0
  | fork p k => pay p + max (worst pay (k false)) (worst pay (k true))

def fare (q : State) := fee (issue q)

theorem contracted (s : Rule) :
    worst fee (translate issue s)=worst fare s := by
  induction s with
  | stop => rfl
  | fork p k ih =>
    rw [translate,worst,worst,ih,ih]
    rfl

def early (r : P) := fare (bar r .z)+fare (bar r .b)

theorem round_cost (r : P) (s : Rule) :
    worst fare (round r s)=early r+max (worst fare s) (worst fare (series (fit r))) := by
  simp only [round,worst,Bool.false_or,Bool.true_or,ite_true,Bool.false_eq_true,ite_false]
  unfold early
  omega

theorem fees :
    early .z=3 ∧ early .b=2 ∧ early .a=4 ∧
    worst fare (series (fit .z))=18 ∧ worst fare (series (fit .b))=18 ∧
    worst fare (series (fit .a))=12 ∧
    worst fare (cheapFour .z)=12 ∧ worst fare (cheapFour .a)=8 ∧ worst fare (cheapFour .b)=10 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem final_cost : worst fare threeFinal=15 := by
  obtain ⟨_,_,_,_,_,_,u,v,w⟩ := fees
  simp only [threeFinal,twoFinal,worst,Bool.false_eq_true,ite_false,ite_true,u,v,w]
  rfl

theorem real_cost : worst fee realLow=24 := by
  obtain ⟨f,g,h,u,v,w,_⟩ := fees
  rw [realLow,contracted,low,round_cost,round_cost,round_cost,final_cost,
    f,g,h,u,v,w]
  rfl

theorem both : Exact realLow ∧ depth realLow=12 ∧ worst fee realLow=24 ∧
    (∀ p : Physical,Exact p → depth realLow≤depth p) :=
  ⟨issued_exact,real_depth,real_cost,fun _ h => real_depth.symm ▸ lower h⟩

end Xinghan.Marked.Listen.Hear
