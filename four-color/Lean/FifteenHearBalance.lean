import FifteenHearBright

/-!
在十四种候选中再问一题。由这一位选择第二种标定，使前三个位置对两个标定都呈奇数个亮。两标定之差刻画剩下的一种颜色。
-/
namespace Xinghan.Marked.Listen.Hear

open Q DASFoundations

variable {q x y : State} {r i j k t u : P}
open Tree
variable {s : Rule}

def pick (z : Bool) : P := if z then .b else .a
def other (t : P) : P := if t=.a then .b else .a

def wide (r : P) : State := ⟨r,.a,.a,.a,.z⟩
def notch (t i : P) := side .z i ^^ side t i

theorem pick_nz (z : Bool) : pick z ≠ .z := by cases z <;> decide

theorem swap_bit (t i : P) (h : t≠.z) :
    (side t i ^^ side (other t) i)=side .z i := by
  revert h; cases t <;> cases i <;> decide

theorem odd_b (x : State) : block x .b=(block x .z ^^ block x .a) := by
  have f (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d)) := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  rw [block,block,block,← (contrast _).1,← (contrast _).1,← (contrast _).1,
    f (side .z x.first),f (side .z x.core)]

def balanced (t : P) (x : State) := Shut x ∧ t≠.z ∧ block x t=true

theorem first_wide (m : r=x.total) (h : Shut x) :
    balanced (pick (lamp (wide r) x)) x := by
  refine ⟨h,pick_nz _,?_⟩
  have a : lamp (wide r) x=(block x .a ^^ side .z x.third) := by
    rw [same_group (q:=wide r) m]
    simp only [block,measure,wide,Bool.xor_assoc]
  rw [a,h.1]
  cases p : block x .a with
  | false =>
    change block x .b=true
    rw [odd_b,h.2,p]; rfl
  | true => exact p

theorem both_one (h : t≠.z) (w : notch t i=false) :
    side .z i=true ∧ side t i=true := by
  revert w h; cases t <;> cases i <;> decide

theorem two_read (h : t≠.z) (v : side .z i=side .z j)
    (w : side t i=side t j) : i=j := by
  revert h v w; cases t <;> cases i <;> cases j <;> decide

theorem same_digit (h : t≠.z) (v : notch t i=notch t j)
    (w : side .z i=side .z j) : i=j := by
  simp only [notch,w,Bool.xor_right_inj] at v
  exact two_read h w v

end Xinghan.Marked.Listen.Hear
