import Std

/-! 左右两次观测。把每段末端倒读一步并交换 C、D，
中间三帧的冲突条件在交换两端时保持不变。 -/

namespace Xinghan.Joint.Fifteen

structure Sight where
  ad : Prop
  low : Prop

def Sight.a (x : Sight) := x.ad ∧ x.low
def Sight.b (x : Sight) := ¬ x.ad ∧ x.low
def Sight.c (x : Sight) := ¬ x.ad ∧ ¬ x.low
def Sight.d (x : Sight) := x.ad ∧ ¬ x.low
def Sight.ac (x : Sight) := x.ad ↔ x.low

/-- p、q 分别为第一次和第二次是否属于 A、B。s 是相邻时刻的 D 信号。 -/
structure Phase where
  g : Prop
  r : Prop
  p : Prop
  q : Prop
  s : Prop

def Phase.first (x : Phase) : Sight := ⟨x.g,x.p⟩
def Phase.last (x : Phase) : Sight := ⟨x.g,x.q⟩
def Phase.inward (x : Phase) : Sight := ⟨x.g,x.q ↔ x.r⟩
def Phase.stable (x : Phase) := x.r → x.g ∧ (x.p ↔ x.q)
def Phase.beside (x y : Phase) :=
  (x.g ↔ y.g) → (x.r ↔ y.r) ∧ (x.p ↔ ¬y.p) ∧ (x.q ↔ ¬y.q)

structure Strip where
  x : Sight
  y : Sight
  s : Prop

def Strip.reversed (e : Strip) : Strip := ⟨e.y,e.x,e.s⟩
def Strip.allowed (e : Strip) :=
  ¬ (e.x.d ∧ e.y.d) ∧ (e.s → e.x.ac ∧ e.y.ac)
def Strip.one (e : Strip) := ¬e.s ∧ e.x.ac
def Strip.two (e : Strip) := ¬e.s ∧ ¬e.x.d ∧ ¬e.y.d
def Strip.three (e : Strip) := ¬e.s ∧ e.y.ac
def Strip.clear (e f : Strip) :=
  ¬ (e.s ∧ f.s) ∧ ¬ (e.one ∧ f.one) ∧ ¬ (e.two ∧ f.two) ∧ ¬ (e.three ∧ f.three)

structure Log where
  l : Phase
  r : Phase
  t : Prop

def Log.rev (x : Log) : Log := ⟨x.r,x.l,x.t⟩
def Log.side (x : Log) : Strip := ⟨x.l.first,x.r.last,x.l.s⟩
def Log.mid (x : Log) : Strip := ⟨x.l.inward,x.r.inward,x.t⟩

def Log.valid (x : Log) :=
  x.l.stable ∧ x.r.stable ∧ x.side.allowed ∧ x.rev.side.allowed ∧ x.mid.allowed

def Log.edge (x y : Log) :=
  x.l.beside y.l ∧ x.r.beside y.r ∧ x.side.clear y.side ∧
    x.rev.side.clear y.rev.side ∧ x.mid.clear y.mid

def Log.face (x y z : Log) :=
  x.valid ∧ y.valid ∧ z.valid ∧ x.edge y ∧ y.edge z ∧ z.edge x

variable {x y z : Log}

theorem Log.rev_rev (x : Log) : x.rev.rev = x := rfl

theorem Log.rev_valid (h : x.valid) : x.rev.valid :=
  ⟨h.2.1,h.1,h.2.2.2.1,h.2.2.1,by
    have := h.2.2.2.2
    simp only [rev,mid,Strip.allowed] at *
    grind only⟩

theorem Strip.reverse_clear {e f : Strip} (h : e.clear f) : e.reversed.clear f.reversed := by
  simp only [reversed,clear,one,two,three] at *
  grind only

theorem Log.rev_edge (h : x.edge y) : x.rev.edge y.rev :=
  ⟨h.2.1,h.1,h.2.2.2.1,h.2.2.1,Strip.reverse_clear h.2.2.2.2⟩

theorem Log.edge_swap (h : x.edge y) : y.edge x := by
  simp only [edge,Phase.beside,Strip.clear] at *
  grind only

theorem Log.reverse (h : x.face y z) : x.rev.face y.rev z.rev :=
  ⟨rev_valid h.1,rev_valid h.2.1,rev_valid h.2.2.1,rev_edge h.2.2.2.1,
    rev_edge h.2.2.2.2.1,rev_edge h.2.2.2.2.2⟩

theorem Log.pivot (h : x.face y z) : y.face z x :=
  ⟨h.2.1,h.2.2.1,h.1,h.2.2.2.2.1,h.2.2.2.2.2,h.2.2.2.1⟩

theorem Log.exchange (h : x.face y z) : y.face x z :=
  ⟨h.2.1,h.1,h.2.2.1,edge_swap h.2.2.2.1,edge_swap h.2.2.2.2.2,edge_swap h.2.2.2.2.1⟩

end Xinghan.Joint.Fifteen
