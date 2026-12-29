import FifteenHearReduce

/-!
正面读出时把参考底稿和第二圈交换，令第三个可变位置是较便宜的那条线。置换坐标不改变异或，可直接复用八题辨认。
-/
namespace Xinghan.Marked.Listen.Hear

open Q DASFoundations

variable {q x y : State} {r i j k t u : P}
open Tree
variable {s : Rule}
variable {z : Bool}

def reverse (x : State) : State := ⟨x.total,x.second,x.first,x.core,x.third⟩

theorem same (q x : State) : lamp (reverse q) (reverse x)=lamp q x := by
  have flip (p v w b : Bool) :
      (w ^^ (v ^^ (p ^^ b)))=(p ^^ (v ^^ (w ^^ b))) := by
    cases p <;> cases v <;> cases w <;> cases b <;> decide
  simp only [lamp,reverse,measure]
  rw [flip]
  rfl

def fit (r : P) := [bar r .a,middle r .a,middle r .b,
  point r .z .a true,point r .z .b true,top r]

theorem cheap_eight (a : r=x.total) (b : r=y.total)
    (u : lamp (bar r .z) x=lamp (bar r .z) y)
    (v : lamp (bar r .b) x=lamp (bar r .b) y)
    (e : see x (series (fit r))=see y (series (fit r))) : x=y := by
  have g := by_series (fit r) e
  have h (q : State) (k : lamp q x=lamp q y) :
      lamp (reverse q) (reverse x)=lamp (reverse q) (reverse y) := by rw [same,same,k]
  have z : reverse x=reverse y := by
    apply all_eight (x:=reverse x) (y:=reverse y) a b (h _ u) (h _ (g (bar r .a) List.mem_cons_self))
    have aux (l : List State) (w : ∀ q ∈ l,lamp q (reverse x)=lamp q (reverse y)) :
        see (reverse x) (series l)=see (reverse y) (series l) := by
      induction l with
      | nil => rfl
      | cons q l ih =>
        simp only [see,series,logBits,w _ List.mem_cons_self]
        exact congrArg _ (ih fun i m => w i (List.mem_cons_of_mem _ m))
    apply aux
    intro q k
    simp only [sixMore,List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl|rfl|rfl|rfl|rfl
    · exact h _ v
    · exact h _ (g (point r .z .a true) (by simp [fit]))
    · exact h _ (g (point r .z .b true) (by simp [fit]))
    · exact h _ (g (middle r .a) (by simp [fit]))
    · exact h _ (g (middle r .b) (by simp [fit]))
    exact h _ (g (top r) (by simp [fit]))
  exact congrArg reverse z

end Xinghan.Marked.Listen.Hear
