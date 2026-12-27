import Std

/-!
# 从实际取色集合读出三角面约束

一个 frame 记录这个位置在一整块中可能取到哪些颜色，以及能否沿允许的点回到 r。
左右两份读数都来自同一面。这里没有列举任何时间记录。
-/

namespace Xinghan.Joint

section
open Classical

structure Frame where
  a : Prop
  b : Prop
  c : Prop
  d : Prop
  side : Prop

variable {u v w : Frame}

def Frame.ad (u : Frame) := u.a ∨ u.d
def Frame.bc (u : Frame) := u.b ∨ u.c
def Frame.ac (u : Frame) := u.a ∨ u.c
def Frame.bd (u : Frame) := u.b ∨ u.d
def Frame.roam (u : Frame) := u.ad ∨ u.b ∧ u.c
def Frame.root (u : Frame) := u.side ∧ u.ad ∧ ¬(u.a ∧ u.d)
def Frame.prevC (u : Frame) := (u.a ∧ ¬u.root) ∨ (u.d ∧ u.root)
def Frame.prevA (u : Frame) := (u.a ∧ u.root) ∨ (u.d ∧ ¬u.root)
def Frame.prevBC (u : Frame) := u.prevC ∨ u.c
def Frame.prevAD (u : Frame) := u.prevA ∨ u.b
def Frame.nonD (u : Frame) := u.ac ∨ u.b
def Frame.prevNonC (u : Frame) := u.prevA ∨ u.bc

def Frame.good (u : Frame) := u.ad ↔ ¬ u.bc

def Frame.link (u v : Frame) :=
  (u.ad → v.ad → (u.a ↔ v.d) ∧ (u.d ↔ v.a)) ∧
  (u.bc → v.bc → (u.b ↔ v.c) ∧ (u.c ↔ v.b)) ∧
  (u.roam → v.roam → (u.side ↔ v.side))

def Frame.mixed (u v w : Frame) :=
  (u.ad ∨ v.ad ∨ w.ad) ∧ (u.bc ∨ v.bc ∨ w.bc)

/-- 两次取色集合的有序对。 -/
structure ViewPair where
  now : Frame
  mid : Frame

variable {x y z : ViewPair}

def ViewPair.swap (x : ViewPair) : ViewPair := ⟨x.mid,x.now⟩

/-- D₀ 和 C₄ 分别等价于 C₂ 和 D₂，不能共存。 -/
def Frame.disjoint (u v : Frame) :=
  (u.d → v.prevNonC) ∧ (v.prevC → u.nonD)

def ViewPair.valid (x : ViewPair) :=
  x.now.good ∧ x.mid.good ∧ x.now.disjoint x.mid ∧ x.mid.disjoint x.now

/-- 一条边不能从两个 AC₀ 端点走到两个 BC₄ 端点，也不能从两个 BD₀
端点走到两个 AD₄ 端点。仅在一个端点的两件事都确定时传给另一端。 -/
def Frame.exclude (u v t w : Frame) :=
  (¬u.bd → ¬v.prevAD → (t.ac → w.prevAD) ∧ (w.prevBC → t.bd)) ∧
  (¬u.ac → ¬v.prevBC → (t.bd → w.prevBC) ∧ (w.prevAD → t.ac))

def ViewPair.next (x y : ViewPair) :=
  x.now.link y.now ∧ x.mid.link y.mid ∧
  Frame.exclude x.now x.mid y.now y.mid ∧
  Frame.exclude x.mid x.now y.mid y.now

def ViewPair.witness (x y z : ViewPair) :=
  ¬x.now.d → ¬x.mid.prevC → ¬y.now.d → ¬y.mid.prevC →
    (z.now.nonD → z.mid.prevC) ∧ (z.mid.prevNonC → z.now.d)

def ViewPair.step (x y z : ViewPair) :=
  x.valid ∧ x.next y ∧ y.next x ∧ x.witness y z ∧ x.swap.witness y.swap z.swap

def ViewPair.triangle (x y z : ViewPair) :=
  x.step y z ∧ y.step z x ∧ z.step x y ∧
  Frame.mixed x.now y.now z.now ∧ Frame.mixed x.mid y.mid z.mid

theorem ViewPair.rot (h : x.triangle y z) : y.triangle z x :=
  ⟨h.2.1,h.2.2.1,h.1,by have := h.2.2.2.1; unfold Frame.mixed at *; grind only,
    by have := h.2.2.2.2; unfold Frame.mixed at *; grind only⟩

theorem ViewPair.symm (h : x.triangle y z) : y.triangle x z := by
  simp only [triangle,step,witness,Frame.mixed] at *
  grind only

end

/-!
# 两份读数上的有向截线

按出发端和到达端分解。每个谓词只看一个点。
符号 A,D 表示靠 p 一侧的固定色，B,C 表示固定的 BC 读数。
靠 r 一侧的固定 A,D 标作 a,d。自由 BC 按所在的一侧接续 a 或 d。
-/

section
open Classical

variable {x y z : ViewPair}

def Frame.la (u : Frame) := u.a ∧ ¬u.d ∧ ¬u.side
def Frame.lb (u : Frame) := u.b ∧ ¬u.c
def Frame.lc (u : Frame) := u.c ∧ ¬u.b
def Frame.ld (u : Frame) := u.d ∧ ¬u.a ∧ ¬u.side
def Frame.ra (u : Frame) := ((u.a ∧ ¬u.d) ∨ (u.b ∧ u.c)) ∧ u.side
def Frame.rd (u : Frame) := ((u.d ∧ ¬u.a) ∧ u.side) ∨ (u.b ∧ u.c ∧ ¬u.side)

/-- 另一方向通过交换两份读数得到。 -/
def ViewPair.leftBank (x : ViewPair) :=
  (x.now.lb ∧ x.mid.lc) ∨ (x.now.lc ∧ x.mid.la) ∨
  (x.now.ra ∧ x.mid.lc) ∨ (x.now.rd ∧ x.mid.lb) ∨ (x.now.ra ∧ x.mid.ra)

def ViewPair.rightBank (x : ViewPair) :=
  (x.now.lb ∧ x.mid.la) ∨ (x.now.ld ∧ x.mid.lb) ∨
  (x.now.lc ∧ (x.mid.lc ∨ x.mid.ld)) ∨
  (x.now.ra ∧ (x.mid.la ∨ x.mid.ld))

def ViewPair.east (x : ViewPair) :=
  (x.now.lb ∧ x.mid.lc) ∨ (x.now.lc ∧ x.mid.lb) ∨
  (x.now.ld ∧ x.mid.ld) ∨ (x.now.rd ∧ x.mid.rd)

def ViewPair.west (x : ViewPair) :=
  (x.now.la ∧ x.mid.la) ∨ (x.now.ld ∧ x.mid.rd) ∨ (x.now.rd ∧ x.mid.ld)

def ViewPair.north (x : ViewPair) :=
  (x.now.la ∧ x.mid.ra) ∨ (x.now.ra ∧ x.mid.la) ∨
  (x.now.lc ∧ x.mid.rd) ∨ (x.now.rd ∧ x.mid.lc)

def ViewPair.south (x : ViewPair) :=
  (x.now.lb ∧ x.mid.ld) ∨ (x.now.ld ∧ x.mid.lb)

def ViewPair.cross (x y : ViewPair) :=
  (x.leftBank ∧ y.rightBank) ∨
  (x.swap.leftBank ∧ y.swap.rightBank) ∨
  (x.east ∧ y.west) ∨ (x.north ∧ y.south)

theorem ViewPair.turn_cross : x.swap.cross y.swap ↔ x.cross y := by
  have e : x.swap.east ↔ x.east := by simp only [east,swap]; grind only
  have w : y.swap.west ↔ y.west := by simp only [west,swap]; grind only
  have n : x.swap.north ↔ x.north := by simp only [north,swap]; grind only
  have s : y.swap.south ↔ y.south := by simp only [south,swap]; grind only
  unfold cross
  rw [e,w,n,s,show x.swap.swap = x from rfl,show y.swap.swap = y from rfl]
  grind only

theorem ViewPair.turn_triangle (h : x.triangle y z) :
    x.swap.triangle y.swap z.swap := by
  have go {a b : ViewPair} (k : a.next b) : a.swap.next b.swap :=
    ⟨k.2.1,k.1,k.2.2.2,k.2.2.1⟩
  have st {a b d : ViewPair} (k : a.step b d) : a.swap.step b.swap d.swap :=
    ⟨⟨k.1.2.1,k.1.1,k.1.2.2.2,k.1.2.2.1⟩,go k.2.1,go k.2.2.1,k.2.2.2.2,k.2.2.2.1⟩
  exact ⟨st h.1,st h.2.1,st h.2.2.1,h.2.2.2.2,h.2.2.2.1⟩

end

/-!
# 端点代换

下列六式直接来自取色谓词的定义。r 侧的 a 和另一侧的 d 各保留
一个任意参数，因而不必事先选定是固定色还是整个自由 BC 分量。
-/

section
open Classical
variable {u : Frame} {x y z : ViewPair}

theorem Frame.expand {a b c d e : Prop} (h : (u.a ↔ a) ∧ (u.b ↔ b) ∧ (u.c ↔ c) ∧
    (u.d ↔ d) ∧ (u.side ↔ e)) : u = ⟨a,b,c,d,e⟩ := by
  cases u
  simp only [Frame.mk.injEq]
  exact ⟨propext h.1,propext h.2.1,propext h.2.2.1,propext h.2.2.2.1,propext h.2.2.2.2⟩

theorem Frame.la_at (k : u.la) (g : u.good) : u = ⟨True,False,False,False,False⟩ := by
  apply Frame.expand
  unfold la at k
  unfold good ad bc at g
  grind only

theorem Frame.lb_at (k : u.lb) (g : u.good) : u = ⟨False,True,False,False,u.side⟩ := by
  apply Frame.expand
  unfold lb at k
  unfold good ad bc at g
  grind only

theorem Frame.lc_at (k : u.lc) (g : u.good) : u = ⟨False,False,True,False,u.side⟩ := by
  apply Frame.expand
  unfold lc at k
  unfold good ad bc at g
  grind only

theorem Frame.ld_at (k : u.ld) (g : u.good) : u = ⟨False,False,False,True,False⟩ := by
  apply Frame.expand
  unfold ld at k
  unfold good ad bc at g
  grind only

theorem Frame.ra_at (k : u.ra) (g : u.good) : u = ⟨u.a,¬u.a,¬u.a,False,True⟩ := by
  apply Frame.expand
  unfold ra at k
  unfold good ad bc at g
  grind only

theorem Frame.rd_at (k : u.rd) (g : u.good) : u = ⟨False,¬u.side,¬u.side,u.side,u.side⟩ := by
  apply Frame.expand
  unfold rd at k
  unfold good ad bc at g
  grind only

def ViewPair.splitAt (x y z : ViewPair) :=
  (x.cross z ∨ z.cross y) ∧ ¬ (x.cross z ∧ z.cross y) ∧
    ¬ y.cross x ∧ ¬ y.cross z ∧ ¬ z.cross x

end

/-!
# 在任意一张面上延续一次有向计数

代入计数两端的定义，第三点的四项取色谓词和侧别均保留为命题。
-/

section
open Classical
variable {x y z : ViewPair}

theorem ViewPair.replaceEnds {a b c d : Frame} (h : x.triangle y z)
    (a₁ : x.now = a) (a₂ : x.mid = b) (b₁ : y.now = c) (b₂ : y.mid = d)
    (k : ViewPair.triangle ⟨a,b⟩ ⟨c,d⟩ z → ViewPair.splitAt ⟨a,b⟩ ⟨c,d⟩ z) :
    x.splitAt y z := by
  subst a b c d
  exact k h

local macro "fill_end " v:ident " by " g:term:max : tactic =>
  `(tactic| first
    | exact Frame.la_at $v $g | exact Frame.lb_at $v $g
    | exact Frame.lc_at $v $g | exact Frame.ld_at $v $g
    | exact Frame.ra_at $v $g | exact Frame.rd_at $v $g)

set_option maxHeartbeats 3500000 in
theorem ViewPair.advance (h : x.triangle y z)
    (channel : (x.leftBank ∧ y.rightBank) ∨ (x.east ∧ y.west) ∨ (x.north ∧ y.south)) :
    x.splitAt y z := by
  simp only [leftBank,rightBank,east,west,north,south] at channel
  rcases channel with ⟨m|m|m|m|m,⟨na,nb⟩|⟨na,nb⟩|⟨na,nb|nb⟩|⟨na,nb|nb⟩⟩ |
    ⟨m|m|m|m,⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩⟩ | ⟨m|m|m|m,⟨na,nb⟩|⟨na,nb⟩⟩
  all_goals obtain ⟨ma,mb⟩ := m
  all_goals
    apply ViewPair.replaceEnds h
      (by fill_end ma by h.1.1.1) (by fill_end mb by h.1.1.2.1)
      (by fill_end na by h.2.1.1.1) (by fill_end nb by h.2.1.1.2.1)
    clear h ma mb na nb
    simp [ViewPair.splitAt,ViewPair.triangle,ViewPair.step,ViewPair.valid,ViewPair.witness,ViewPair.next,
    Frame.link,Frame.mixed,Frame.good,Frame.disjoint,Frame.exclude,
    ViewPair.cross,ViewPair.leftBank,ViewPair.rightBank,ViewPair.east,ViewPair.west,
    ViewPair.north,ViewPair.south,ViewPair.swap,
    Frame.la,Frame.lb,Frame.lc,Frame.ld,Frame.ra,Frame.rd,Frame.prevNonC,Frame.prevBC,
    Frame.prevAD,Frame.nonD,Frame.prevA,Frame.prevC,Frame.root,Frame.roam,Frame.bd,Frame.ac,
    Frame.ad,Frame.bc,Classical.em]
    all_goals first
      | grind (branches := 320) only
      | by_cases t : x.now.side <;> grind (branches := 900) only

theorem ViewPair.follow (h : x.triangle y z) (m : x.cross y) : x.splitAt y z := by
  rcases m with t|t|t|t
  · exact ViewPair.advance h (.inl t)
  · have k := ViewPair.advance (ViewPair.turn_triangle h) (.inl t)
    simpa only [splitAt,turn_cross] using k
  · exact ViewPair.advance h (.inr (.inl t))
  · exact ViewPair.advance h (.inr (.inr t))

end

end Xinghan.Joint
