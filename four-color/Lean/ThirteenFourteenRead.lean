import Std

/-! 抽取相对时刻 −2 到 6 的 D 信号。三个相邻信号分别判定 C、B、D，全空即为 A。 -/

namespace Xinghan.Joint.Fourteen


structure Read where
  n : Prop
  m : Prop
  p : Prop
  q : Prop
  r : Prop
  s : Prop
  u : Prop
  v : Prop
  w : Prop

def gap (a b c : Prop) := ¬(a ∧ b) ∧ ¬(a ∧ c) ∧ ¬(b ∧ c)
def off (a b c : Prop) := ¬a ∧ ¬b ∧ ¬c

def Read.a (x : Read) := off x.n x.m x.p
def Read.h (x : Read) := off x.p x.q x.r
def Read.k (x : Read) := off x.u x.v x.w

def Read.ok (x : Read) :=
  gap x.n x.m x.p ∧ gap x.m x.p x.q ∧ gap x.p x.q x.r ∧ gap x.q x.r x.s ∧
  gap x.r x.s x.u ∧ gap x.s x.u x.v ∧ gap x.u x.v x.w ∧ ¬(x.n ∧ x.w)

def disjoint (x y : Read) :=
  ¬(x.n ∧ y.n) ∧ ¬(x.m ∧ y.m) ∧ ¬(x.p ∧ y.p) ∧ ¬(x.q ∧ y.q) ∧ ¬(x.r ∧ y.r) ∧
  ¬(x.s ∧ y.s) ∧ ¬(x.u ∧ y.u) ∧ ¬(x.v ∧ y.v) ∧ ¬(x.w ∧ y.w)

def clear (x y : Read) :=
  ¬(x.a ∧ y.a) ∧ ¬(off x.m x.p x.q ∧ off y.m y.p y.q) ∧ ¬(x.h ∧ y.h) ∧
  ¬(off x.q x.r x.s ∧ off y.q y.r y.s) ∧ ¬(off x.r x.s x.u ∧ off y.r y.s y.u) ∧
  ¬(off x.s x.u x.v ∧ off y.s y.u y.v) ∧ ¬(x.k ∧ y.k)

def limits (x y : Read) :=
  ¬ (x.a ∧ y.p ∧ ((x.v ∧ y.w) ∨ (x.w ∧ y.v))) ∧
  ¬ (x.m ∧ y.n ∧ ((x.k ∧ y.u) ∨ (x.u ∧ y.k)))

def beside (x y : Read) := disjoint x y ∧ clear x y ∧ limits x y ∧ limits y x

structure corner (x y z : Read) : Prop where
  i : x.ok
  j : y.ok
  k : z.ok
  ij : beside x y
  jk : beside y z
  ki : beside z x
  hit : x.n ∨ y.n ∨ z.n ∨ x.w ∨ y.w ∨ z.w

end Xinghan.Joint.Fourteen
