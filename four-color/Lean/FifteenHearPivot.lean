import FifteenHearDecision

/-!
为了节省新增点，把第二次提问的盲点从一改成二。全灭后确认的末位改成一，前三位平衡关系原样保留。
-/
namespace Xinghan.Marked.Listen.Hear

open Q DASFoundations

variable {q x y : State} {r i j k t u : P}
open Tree
variable {s : Rule}
variable {z : Bool}

def late (x : State) := x.third=.a ∧ block x .z=true
def mate (x : State) := {x with third := .b}

def silentPair (r : P) (x : State) :=
  lamp (bar r .z) x=false ∧ lamp (bar r .b) x=false

theorem pivot (a : r=x.total) (h : silentPair r x) : late x := by
  obtain ⟨m,n⟩ := h
  rw [bar_value a] at m n
  have f (v : Bool) (t : P) (m : (v ^^ side .z t)=false) (n : (v ^^ side .b t)=false) :
      t=.a ∧ v=true := by revert m n; cases v <;> cases t <;> decide
  exact f _ _ m n

theorem indicates (h : late x) (r : P) : lamp (bar r .a) x=decide (r=x.total) := by
  by_cases m : r=x.total
  · rw [bar_value m,h.1,h.2]; simp [m,side]
  rw [different (q:=bar r .a) m]
  exact (decide_eq_false m).symm

def pivotKey (z : Bool) := if z then P.a else P.b

theorem top_value (a : r=x.total) (h : late x) :
    lamp (top r) x=block x .a := by
  rw [same_group (q:=top r) a]
  simp only [measure,top,h.1,block]
  rw [show side .a .a=false from rfl,Bool.xor_false]

theorem pivot_balance (a : r=x.total) (h : late x) :
    balanced (pivotKey (lamp (top r) x)) (mate x) := by
  rw [top_value a h]
  refine ⟨⟨rfl,h.2⟩,?_,?_⟩
  · cases block x .a <;> decide
  change block x (pivotKey (block x .a))=true
  cases e : block x .a with
  | true => exact e
  | false =>
    change block x .b=true
    rw [odd_b,h.2,e]; rfl

theorem pivot_notch (a : r=x.total) (h : late x) (t : P) (z : Bool) :
    lamp (point r .z t z) x=notch t (spot x z) := by
  have n : lamp (twin r .z .z) x=false := by rw [uniform a,h.1,h.2];rfl
  have f := moved_one a .z t z
  rwa [n,Bool.false_xor] at f

end Xinghan.Marked.Listen.Hear
