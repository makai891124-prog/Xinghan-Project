import FifteenHearTwelve

/-!
先在每组问两题，只换第四个位置的盲点。若本组两灯全灭，第四位已经确定，前三位有一个奇偶约束，再换一次盲点必亮。
-/
namespace Xinghan.Marked.Listen.Hear

open Q DASFoundations

variable {q x y : State} {r i j k t u : P}
open Tree
variable {s : Rule}

def bar (r t : P) : State := ⟨r,.z,.z,.z,t⟩

def block (x : State) (t : P) :=
  side t x.core ^^ (side t x.first ^^ side t x.second)

theorem same_group (h : q.total=x.total) : lamp q x=measure q x := by simp [lamp,h]

theorem different (h : q.total≠x.total) : lamp q x=false := by simp [lamp,h]

theorem bright {r t : P} (h : lamp (bar r t) x=true) : r=x.total := by
  exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).1

theorem bar_value (h : r=x.total) (t : P) :
    lamp (bar r t) x = (block x .z ^^ side t x.third) := by
  rw [same_group (q:=bar r t) h]
  simp only [block,measure,bar,Bool.xor_assoc]

theorem blind {p : Bool} (a : (p ^^ side .z i)=false)
    (b : (p ^^ side .a i)=false) : i=.b ∧ p=true := by
  revert a b
  cases p <;> cases i <;> decide

def Shut (x : State) := x.third=.b ∧ block x .z=true

theorem shut (h : r=x.total) (a : lamp (bar r .z) x=false)
    (b : lamp (bar r .a) x=false) : Shut x := by
  rw [bar_value h] at a b
  exact blind a b

theorem tell (h : Shut x) (r : P) : lamp (bar r .b) x=decide (r=x.total) := by
  by_cases m : r=x.total
  · rw [bar_value m,h.1,h.2]; simp [m,side]
  rw [different (q:=bar r .b) m]
  exact (decide_eq_false m).symm

theorem contrast (i : P) :
    (side .z i ^^ side .a i)=side .b i ∧ (side .z i ^^ side .b i)=side .a i := by
  cases i <;> decide

theorem identify (v : side .a i=side .a j) (w : side .b i=side .b j) : i=j := by
  revert v w; cases i <;> cases j <;> decide

theorem paired (v : side .z i=side .z j) (w : side .a i=side .a j) : i=j := by
  revert v w; cases i <;> cases j <;> decide

theorem recognized {p o : Bool} (a : (p ^^ side .z i) = (o ^^ side .z j))
    (b : (p ^^ side .a i) = (o ^^ side .a j))
    (c : (p ^^ side .b i) = (o ^^ side .b j)) : i=j := by
  have h := congr (congrArg Bool.xor a) b
  have k := congr (congrArg Bool.xor a) c
  have drop (p u v : Bool) : ((p ^^ u) ^^ (p ^^ v))=(u ^^ v) := by
    cases p <;> cases u <;> cases v <;> decide
  rw [drop,drop,(contrast _).1,(contrast _).1] at h
  rw [drop,drop,(contrast _).2,(contrast _).2] at k
  exact identify k h

end Xinghan.Marked.Listen.Hear
