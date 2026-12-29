import FifteenHearSign

/-!
一题全灭还剩四十一种。两题共同全灭的数量等于八十三加两题符号乘积和，再除以四。因此至少还剩十四种。
-/
namespace Xinghan.Marked.Listen.Hear

open Q DASFoundations

variable {q x y : State} {r i j k t u : P}
open Tree
variable {s : Rule}

def units (_ : State) : Int := 1

theorem number (r : P) : four r units=81 := by rfl

theorem forty_one (r : P) (q : State) :
    four r (fun x => yes (!measure q x)) = 41 := by
  have e : (fun x => (2:Int)*yes (!measure q x)) =
      (fun x => units x+sign (measure q x)) := by
    funext x
    cases measure q x <;> rfl
  have h := congrArg (four r) e
  change four r (fun x => 2*yes (!measure q x))=four r (fun x => units x+sign (measure q x)) at h
  rw [four_scale,four_add,number,single_sum] at h
  omega

def meet (a b : State) := fun x => yes ((!measure a x) && (!measure b x))

theorem overlap (r : P) (a b : State) :
    4*four r (meet a b) =
    83+four r (fun x => sign (measure a x)*sign (measure b x)) := by
  have e : (fun x => (4:Int)*meet a b x) =
      (fun x => (units x+sign (measure a x))+
        (sign (measure b x)+sign (measure a x)*sign (measure b x))) := by
    funext x
    unfold meet
    cases measure a x <;> cases measure b x <;> rfl
  rw [← four_scale,e,four_add,four_add,four_add,number,single_sum,single_sum]
  omega

theorem fourteen (r : P) (a b : State) : 14≤four r (meet a b) := by
  have := overlap r a b
  have := joint_sum r a b
  omega

end Xinghan.Marked.Listen.Hear
