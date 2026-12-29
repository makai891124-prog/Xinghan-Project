import FifteenHearBalance

/-!
两次对比读到第二、三位各自是否偏离第三色。若两位都偏离，它们的第一标定相同，由此最后只要再问一个位置。
-/
namespace Xinghan.Marked.Listen.Hear

open Q DASFoundations

variable {q x y : State} {r i j k t u : P}
open Tree
variable {s : Rule}

theorem paired_notches (h : balanced t x) (a : notch t x.first=true)
    (b : notch t x.second=true) : side .z x.first=side .z x.second := by
  have c : (side .z x.first ^^ side .z x.second)=(side t x.first ^^ side t x.second) := by
    unfold notch at a b
    revert a b
    cases side .z x.first <;> cases side .z x.second <;>
      cases side t x.first <;> cases side t x.second <;> decide
  have d : side .z x.core=side t x.core := by
    have e := h.1.2.trans h.2.2.symm
    simp only [block,c,Bool.xor_left_inj] at e
    exact e
  have g := h.1.2
  have f := both_one h.2.1 (i:=x.core) (by simp [notch,d])
  rw [block,f.1] at g
  revert g; cases side .z x.first <;> cases side .z x.second <;> decide

def spot (x : State) (z : Bool) := if z then x.second else x.first

theorem bits_suffice (hx : balanced t x) (hy : balanced t y)
    (n : notch t x.first=notch t y.first) (m : notch t x.second=notch t y.second)
    (p : side .z (spot x (notch t x.second))=side .z (spot y (notch t x.second))) :
    x.first=y.first ∧ x.second=y.second := by
  have h := hx.2.1
  cases a : notch t x.second with
  | false =>
    rw [a] at p
    exact ⟨same_digit h n p,same_digit h m
      ((both_one h a).1.trans (both_one h (m.symm.trans a)).1.symm)⟩
  | true =>
    rw [a] at p
    change side .z x.second=side .z y.second at p
    refine ⟨same_digit h n ?_,same_digit h m p⟩
    cases b : notch t x.first with
    | false => exact (both_one h b).1.trans (both_one h (n.symm.trans b)).1.symm
    | true =>
      exact (paired_notches hx b a).trans
        (p.trans (paired_notches hy (n.symm.trans b) (m.symm.trans a)).symm)

theorem restore (a : x.total=y.total) (hx : balanced t x) (hy : balanced t y)
    (n : x.first=y.first) (m : x.second=y.second) : x=y := by
  have f := hx.1.2.trans hy.1.2.symm
  have g := hx.2.2.trans hy.2.2.symm
  simp only [block,n,m,Bool.xor_left_inj] at f g
  have i := two_read hx.2.1 f g
  have j := hx.1.1.trans hy.1.1.symm
  cases x; cases y; simp_all only

end Xinghan.Marked.Listen.Hear
