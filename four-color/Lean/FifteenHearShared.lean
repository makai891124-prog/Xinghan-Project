import FifteenHearPivot

/-!
选一条较便宜的真实探针。利用已经知道的回答抵消其余三项。由两题的异或补回需要的最后一位。
-/
namespace Xinghan.Marked.Listen.Hear

open Q DASFoundations

variable {q x y : State} {r i j k t u : P}
open Tree
variable {s : Rule}
variable {z : Bool}

def joint (r : P) : State := ⟨r,.a,.b,.a,.a⟩

theorem shared (a : r=x.total) : (lamp (top r) x ^^ lamp (joint r) x)=side .z x.first := by
  rw [same_group (q:=top r) a,same_group (q:=joint r) a]
  have e (u v w t : Bool) :
      ((u ^^ (v ^^ t)) ^^ (u ^^ (w ^^ t)))=(v ^^ w) := by
    cases u <;> cases v <;> cases w <;> cases t <;> decide
  simp only [measure,top,joint]
  rw [e]
  exact swap_bit _ _ (by decide : P.a≠.z)

theorem shared2 (t i : P) (h : t≠.z) :
    (notch t i ^^ notch (other t) i)=side .z i := by
  revert h; cases t <;> cases i <;> decide

def close (r t : P) (z : Bool) := if z then point r .z (other t) true else joint r

def last (r t : P) : Rule :=
  fork (point r .z t true) fun z =>
  fork (point r .z t false) fun _ =>
  fork (close r t z) fun _ => stop

def cheapFour (r : P) : Rule :=
  fork (top r) fun z => last r (pivotKey z)

theorem equal_spot (a : r=x.total) (b : r=y.total) (hx : late x) (hy : late y)
    (nz : t≠.z) (q : lamp (top r) x=lamp (top r) y)
    (u : lamp (point r .z t true) x=lamp (point r .z t true) y)
    (w : lamp (close r t (lamp (point r .z t true) x)) x=
      lamp (close r t (lamp (point r .z t true) x)) y) :
    side .z (spot x (notch t x.second))=side .z (spot y (notch t x.second)) := by
  rw [pivot_notch a hx] at w
  change lamp (close r t (notch t x.second)) x=lamp (close r t (notch t x.second)) y at w
  cases v : notch t x.second with
  | false =>
    rw [v] at w
    change side .z x.first=side .z y.first
    rw [← shared a,← shared b,q]
    exact congrArg (xor (lamp (top r) y)) w
  | true =>
    rw [v] at w
    change lamp (point r .z (other t) true) x=lamp (point r .z (other t) true) y at w
    rw [pivot_notch a hx,pivot_notch b hy] at u w
    rw [← shared2 t _ nz,← shared2 t _ nz]
    exact congr (congrArg Bool.xor u) w

end Xinghan.Marked.Listen.Hear
