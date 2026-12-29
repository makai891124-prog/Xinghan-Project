import FifteenFareReal

/-!
读过同组的 0000 全灭题后，可以单独读第二、三位。对 1101 和 1201 作异或还能得到第二位相对零的比较值。
-/
namespace Xinghan.Marked.Listen.Hear.Trade

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P}
variable {s f g : Rule} {z : Bool}

def forkAt (r : P) (t : P) (z : Bool) := point r .z t z
def initial (r : P) (x : State) := r=x.total ∧ lamp (bar r .z) x=false

theorem inspect (h : initial r x) (t : P) (z : Bool) :
    lamp (forkAt r t z) x=notch t (spot x z) := by
  have f := moved_one h.1 .z t z
  have d : lamp (twin r .z .z) x=false := h.2
  rwa [d,Bool.false_xor] at f

theorem ask1 (h : initial r x) (z : Bool) :
    lamp (forkAt r .a z) x=side .b (spot x z) := by
  rw [inspect h]; exact (contrast _).1

theorem ask2 (h : initial r x) (z : Bool) :
    lamp (forkAt r .b z) x=side .a (spot x z) := by
  rw [inspect h]; exact (contrast _).2

theorem build (a : x.total=y.total) (i : x.core=y.core) (j : x.first=y.first)
    (k : x.second=y.second) (u : x.third=y.third) : x=y := by
  cases x; cases y
  simp_all only

theorem core (m : x.first=y.first) (n : x.second=y.second)
    (p : block x .z=block y .z) (q : block x .a=block y .a) : x.core=y.core := by
  simp only [block,m,n,Bool.xor_left_inj] at p q
  exact paired p q

theorem shared_xor (a b c d : Bool) :
    (((a ^^ (b ^^ d)) ^^ (a ^^ (c ^^ d))))=(b ^^ c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def twins (r t : P) : State := ⟨r,.a,t,.z,.a⟩

theorem read_joint (h : r=x.total) :
    (lamp (twins r .a) x ^^ lamp (twins r .b) x)=side .z x.first := by
  rw [same_group (q:=twins r .a) h,same_group (q:=twins r .b) h]
  simp only [twins,measure,shared_xor]
  exact swap_bit _ _ (by decide : P.a≠.z)

end Xinghan.Marked.Listen.Hear.Trade
