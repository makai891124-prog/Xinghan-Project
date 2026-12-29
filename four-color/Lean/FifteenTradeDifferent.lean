import FifteenTradeEven

/-!
如果前三位相对零和一都给出偶数，第二、三位互不相等。三道题足以找回这两位。
-/
namespace Xinghan.Marked.Listen.Hear.Trade

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P}
variable {s f g : Rule} {z : Bool}

def differentThree : Rule :=
  fork (test .a false) fun z =>
  fork (test .a true) fun _ =>
  on (test .b (!z))

theorem different_three (hx : even x) (hy : even y) (u : block x .a=false)
    (v : block y .a=false) (e : see x differentThree=see y differentThree) : x=y := by
  rw [differentThree] at e
  obtain ⟨i,t⟩ := first e
  obtain ⟨j,k⟩ := first t
  have l := end_on k
  rw [e1 hx,e1 hy] at i j
  rw [e1 hx,e2 hx,e2 hy] at l
  change side .b x.first=side .b y.first at i
  change side .b x.second=side .b y.second at j
  change side .a (spot x (!(side .b x.first)))=side .a (spot y (!(side .b x.first))) at l
  apply gather hx hy (u.trans v.symm)
  all_goals cases f : side .b x.first <;> rw [f] at l
  · exact (off f).trans (off (i.symm.trans f)).symm
  · exact identify l i
  · exact identify l j
  change side .a x.first=side .a y.first at l
  cases q : side .b x.second with
  | false => exact (off q).trans (off (j.symm.trans q)).symm
  | true =>
    have l1 := both_differ (Ne.symm (distinct hx u)) q f
    have l2 := both_differ (Ne.symm (distinct hy v)) (j.symm.trans q) (i.symm.trans f)
    rw [l] at l1
    exact identify (l1.trans l2.symm) j

def cross : State := ⟨.a,.z,.a,.b,.z⟩

theorem read_cross (h : even x) :
    lamp cross x=(side .b x.first ^^ side .a x.second) := by
  have aux (a b c d e f : Bool) :
      ((a ^^ (b ^^ (c ^^ f))) ^^ (a ^^ (d ^^ (e ^^ f))))=((b ^^ d) ^^ (c ^^ e)) := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
  have y := (initial_even h).2
  have l : (lamp (bar .a .z) x ^^ lamp cross x)=(side .b x.first ^^ side .a x.second) := by
    rw [same_group (q:=bar .a .z) h.1.symm,same_group (q:=cross) h.1.symm]
    simp only [measure,bar,cross]
    rw [aux,(contrast _).1,(contrast _).2]
  rwa [y,Bool.false_xor] at l

end Xinghan.Marked.Listen.Hear.Trade
