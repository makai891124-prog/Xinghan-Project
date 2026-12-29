import FifteenTradeDifferent

/-!
偶数分支的另一种可能是第二位为二与第三位为一不能同时发生。用 0120 测量两件事的异或，剩余两问就够。
-/
namespace Xinghan.Marked.Listen.Hear.Trade

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P}
variable {s f g : Rule} {z : Bool}

def crossPair : Rule :=
  fork (test .a false) fun z => on (if z then test .b false else test .a true)

def crossThree : Rule :=
  fork cross fun z => if z then crossPair else series [test .b false,test .a true]

theorem cross_dark (h : even x) (p : block x .a=true) (q : lamp cross x=false) :
    side .b x.first=true ∧ side .a x.second=true := by
  rw [read_cross h] at q
  have w := no_cross h p
  cases v : side .b x.first <;> cases u : side .a x.second <;> rw [v,u] at q
  · exact (w v u).elim
  · cases q
  · cases q
  exact ⟨rfl,rfl⟩

theorem cross_bright (h : even x) (k : even y)
    (p : lamp cross x=true) (q : lamp cross y=true)
    (e : see x crossPair=see y crossPair) : x.first=y.first ∧ x.second=y.second := by
  rw [crossPair] at e
  obtain ⟨u,f⟩ := first e
  have c := end_on f
  rw [e1 h,e1 k] at u
  rw [e1 h] at c
  rw [read_cross h] at p
  rw [read_cross k] at q
  change side .b x.first=side .b y.first at u
  change lamp (if side .b x.first then test .b false else test .a true) x =
    lamp (if side .b x.first then test .b false else test .a true) y at c
  have a := p.trans q.symm
  rw [u,Bool.xor_right_inj] at a
  cases t : side .b x.first with
  | true =>
    have fx : side .a x.second=false := by simpa [t] using p
    simp only [t,ite_true,e2 h,e2 k] at c
    exact ⟨identify c u,(off fx).trans (off (a.symm.trans fx)).symm⟩
  | false =>
    simp only [t,Bool.false_eq_true,ite_false,e1 h,e1 k] at c
    exact ⟨(off t).trans (off (u.symm.trans t)).symm,identify a c⟩

theorem cross_three (hx : even x) (hy : even y) (u : block x .a=true)
    (v : block y .a=true) (e : see x crossThree=see y crossThree) : x=y := by
  rw [crossThree] at e
  obtain ⟨t,k⟩ := first e
  cases w : lamp cross x with
  | true =>
    rw [w] at k
    have f := cross_bright hx hy w (t.symm.trans w) k
    exact gather hx hy (u.trans v.symm) f.1 f.2
  | false =>
    simp only [w,Bool.false_eq_true,ite_false] at k
    have f := by_series _ k
    have i := f (test .b false) (by simp)
    have j := f (test .a true) (by simp)
    rw [e2 hx,e2 hy] at i
    rw [e1 hx,e1 hy] at j
    have p := cross_dark hx u w
    have q := cross_dark hy v (t.symm.trans w)
    exact gather hx hy (u.trans v.symm) (identify i (p.1.trans q.1.symm))
      (identify (p.2.trans q.2.symm) j)

def evenFour := fork (wide .a) fun z => if z then crossThree else differentThree

theorem wide_even (h : even x) : lamp (wide .a) x=block x .a := by
  change lamp (twin .a .a .z) x=_
  rw [uniform h.1.symm,h.2.1]
  simp [side]

theorem even_four (hx : even x) (hy : even y)
    (e : see x evenFour=see y evenFour) : x=y := by
  rw [evenFour] at e
  obtain ⟨t,k⟩ := first e
  rw [wide_even hx,wide_even hy] at t
  rw [wide_even hx] at k
  cases h : block x .a <;> rw [h] at k
  · exact different_three hx hy h (t.symm.trans h) k
  exact cross_three hx hy h (t.symm.trans h) k

end Xinghan.Marked.Listen.Hear.Trade
