import ThirteenFourteenRead

/-! 两个有向配对。每一个端点只读取三个时刻的颜色，介于其间的信号用于证明延续。 -/

namespace Xinghan.Joint.Fourteen


def Read.west (x : Read) :=
  (x.p ∧ x.w) ∨ (x.n ∧ x.h) ∨ (x.m ∧ x.v) ∨ (¬x.n ∧ x.r ∧ x.k)

def Read.east (x : Read) :=
  (x.n ∧ x.r) ∨ ((x.m ∧ x.h) ∨ (x.a ∧ x.q)) ∧ ¬x.v ∧ ¬x.w

def Read.north (x : Read) :=
  (x.n ∧ x.h ∧ ¬x.u) ∨ (x.m ∧ x.k) ∨ (x.q ∧ x.v) ∨
  (¬x.m ∧ ¬x.n ∧ ¬x.q ∧ x.u)

def Read.south (x : Read) :=
  ((x.m ∨ x.n) ∧ x.u) ∨ (x.r ∧ x.w) ∨
  (¬x.m ∧ ¬x.n ∧ ¬x.q ∧ ¬x.r ∧ ¬x.u ∧ ¬x.w)

def arrow (x y : Read) := (x.west ∧ y.east) ∨ (x.north ∧ y.south)

variable {x y z : Read}

theorem beside.flip (h : beside x y) : beside y x := by
  unfold beside disjoint clear at *
  grind only

theorem corner.turn (c : corner x y z) : corner y z x :=
  ⟨c.j,c.k,c.i,c.jk,c.ki,c.ij,by have := c.hit; grind only⟩

theorem corner.reverse (c : corner x y z) : corner x z y :=
  ⟨c.i,c.k,c.j,c.ki.flip,c.jk.flip,c.ij.flip,by have := c.hit; grind only⟩

end Xinghan.Joint.Fourteen
