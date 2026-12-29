import FifteenHearSpot

/-!
两次全灭后，在已知组内用四道真实可实现的问题辨认所有剩余候选。第一道选标定，第二道同时决定最后一道问哪一个位置。
-/
namespace Xinghan.Marked.Listen.Hear

open Q DASFoundations

variable {q x y : State} {r i j k t u : P}
open Tree
variable {s : Rule}

def lastThree (r t : P) : Rule :=
  fork (point r .z t true) fun z =>
  fork (point r .z t false) fun _ =>
  fork (point r t (other t) z) fun _ => stop

def lastFour (r : P) : Rule :=
  fork (wide r) fun z => lastThree r (pick z)

theorem finish_three (a : r=x.total) (b : r=y.total) (hx : balanced t x)
    (hy : balanced t y) (e : see x (lastThree r t)=see y (lastThree r t)) : x=y := by
  rw [lastThree] at e
  obtain ⟨u,c⟩ := first e
  obtain ⟨w,d⟩ := first c
  have g := (first d).1
  rw [notched a hx.1,notched b hy.1] at u w
  rw [looked a hx,looked b hy,notched a hx.1] at g
  have p := bits_suffice hx hy w u g
  exact restore (a.symm.trans b) hx hy p.1 p.2

theorem finish_four (a : r=x.total) (b : r=y.total) (hx : Shut x) (hy : Shut y)
    (e : see x (lastFour r)=see y (lastFour r)) : x=y := by
  rw [lastFour] at e
  obtain ⟨u,c⟩ := first e
  have h := first_wide b hy
  rw [← u] at h
  exact finish_three a b (first_wide a hx) h c

theorem four_depth (r : P) : depth (lastFour r)=4 := by rfl

end Xinghan.Marked.Listen.Hear
