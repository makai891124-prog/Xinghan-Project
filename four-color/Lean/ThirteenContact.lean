import ThirteenIncidence

/-!
# BC 位交换处的有向延续

以下用一对取色记录出发列与中间块。离开控制分量时，返回列与出发列
逐点相同。在控制分量及其相邻三角面上，交换 B 和 C 即为返回列。
-/

namespace Xinghan.Joint

open Classical

variable {x y z : ViewPair} {k : Frame}

/-- 一方向的点、边、面三项限制。 -/
def ViewPair.leg (x y z : ViewPair) :=
  x.now.disjoint x.mid ∧ Frame.exclude x.now x.mid y.now y.mid ∧
  Frame.exclude y.now y.mid x.now x.mid ∧ x.witness y z

def ViewPair.traverse (x y z : ViewPair) :=
  x.leg y z ∧ y.leg z x ∧ z.leg x y

def ViewPair.route (x y z : ViewPair) :=
  x.now.link y.now ∧ y.now.link z.now ∧ z.now.link x.now ∧
    Frame.mixed x.now y.now z.now

def ViewPair.restore (x : ViewPair) : ViewPair :=
  ⟨⟨x.now.a,x.now.bc,x.now.bc,x.now.d,x.now.side⟩,x.mid⟩

def ViewPair.reverseBC (x : ViewPair) : ViewPair :=
  ⟨x.mid,⟨x.now.a,x.now.c,x.now.b,x.now.d,x.now.side⟩⟩

def ViewPair.outside (x : ViewPair) :=
  x.now.good ∧ x.mid.good ∧ ¬x.now.side ∧ ¬(x.now.b ∧ x.now.c)

/-- 出发时是 B，中间块中是 r 所在 AD 分量的 D。 -/
def ViewPair.contact (x : ViewPair) := x.now.b ∧ x.mid.d ∧ x.mid.root

def ViewPair.patch (x y z : ViewPair) :=
  x.outside ∧ y.outside ∧ z.outside ∧
  x.route y z ∧ x.swap.route y.swap z.swap ∧
  x.traverse y z ∧ x.reverseBC.traverse y.reverseBC z.reverseBC

def ViewPair.correction (x y : ViewPair) :=
  (x.now.la ∧ x.mid.lc) ∧ (y.now.lc ∧ y.mid.lb)

def ViewPair.localMark (x y : ViewPair) :=
  x.restore.cross y.restore ∨ x.correction y

def ViewPair.continues (x y z : ViewPair) :=
  (x.localMark z ∨ z.localMark y) ∧ ¬ (x.localMark z ∧ z.localMark y) ∧
    ¬ y.localMark x ∧ ¬ y.localMark z ∧ ¬ z.localMark x

theorem ViewPair.mark_out (l : x.outside) (r : y.outside) (m : x.localMark y) :
    ((x.now.la ∧ x.mid.lc) ∧ ((y.now.la ∧ (y.mid.lb ∨ y.mid.ra)) ∨
      (y.now.ld ∧ (y.mid.lc ∨ y.mid.ra)) ∨ (y.now.lc ∧ y.mid.lb))) ∨
    ((x.now.la ∧ x.mid.ra) ∧ (y.now.ld ∧ y.mid.lb)) ∨
    ((x.now.ld ∧ x.mid.ld) ∧ ((y.now.la ∧ y.mid.la) ∨
      (y.now.ld ∧ y.mid.rd) ∨ (y.now.bc ∧ y.mid.ld))) ∨
    ((x.now.bc ∧ x.mid.rd) ∧ ((y.now.la ∧ y.mid.la) ∨
      (y.now.ld ∧ y.mid.rd) ∨ (y.now.bc ∧ y.mid.ld))) ∨
    ((x.now.bc ∧ (x.mid.lb ∨ x.mid.lc)) ∧ (y.now.ld ∧ y.mid.lb)) := by
  have form (t : ViewPair) (g : t.outside) :
      (t.restore.now.la ↔ t.now.la) ∧ (t.restore.now.ld ↔ t.now.ld) ∧
      ¬t.restore.now.lb ∧ ¬t.restore.now.lc ∧ ¬t.restore.now.ra ∧
      (t.restore.now.rd ↔ t.now.bc) := by
    simp [restore,Frame.la,Frame.lb,Frame.lc,Frame.ld,Frame.ra,Frame.rd,g.2.2.1]
  obtain ⟨a,b,c,d,e,f⟩ := form _ l
  obtain ⟨g,h,i,j,k,w⟩ := form _ r
  simp [localMark,cross,leftBank,rightBank,east,west,north,south,swap,correction,
    a,b,c,d,e,f,g,h,i,j,k,w,show x.restore.mid = x.mid from rfl,
    show y.restore.mid = y.mid from rfl] at m
  grind only

theorem Frame.bc_out (a : k.bc) (b : k.good) (c : ¬k.side) (d : ¬(k.b ∧ k.c)) :
    k = ⟨False,k.b,¬k.b,False,False⟩ := by
  apply Frame.expand
  simp only [good,ad,bc] at *
  grind only

end Xinghan.Joint
