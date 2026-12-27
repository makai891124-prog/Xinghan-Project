import ThirteenFrame

/-!
# 只在一端逐点覆盖时的局部读数

面对一条从大块 P 经过 Q 回到 P 的路，保留 P 的两次取色集合。
在 AD 组，low、high 指 A、D。在 BC 组，low、high 指 B、C。
返回列已按 r 侧换标，使 low 在外侧 AD 对应时刻四的 C，在内侧对应 A。
near 是 r 侧，行走只经过 AD 或有两种 BC 读数的位置。
-/

namespace Xinghan.Joint
open Classical

structure Window where
  ad : Prop
  near : Prop
  low : Prop
  high : Prop
  backL : Prop
  backH : Prop

structure Gate where
  left : Window
  right : Frame

variable {u w : Window} {x y z : Gate}

def Window.opened (u : Window) := (u.low ∨ u.backL) ∧ (u.high ∨ u.backH)
def Window.walk (u : Window) := u.ad ∨ u.opened

/-- AD 或外侧 BC 上，两列至少保留一种共同取值。 -/
def Window.overlap (u : Window) :=
  (u.low ∨ u.high) ∧ (u.backL ∨ u.backH) ∧
  (u.ad ∨ ¬u.near → (u.low ∧ u.backL) ∨ (u.high ∧ u.backH))

def Window.link (u w : Window) :=
  ((u.ad ↔ w.ad) → (u.low ↔ w.high) ∧ (u.high ↔ w.low) ∧
    (u.backL ↔ w.backH) ∧ (u.backH ↔ w.backL)) ∧
  (u.walk → w.walk → (u.near ↔ w.near))

def Window.mixed (u w t : Window) := (u.ad ∨ w.ad ∨ t.ad) ∧ (¬u.ad ∨ ¬w.ad ∨ ¬t.ad)

def Window.ac (u : Window) := (u.ad ∧ u.low) ∨ (¬u.ad ∧ u.high)
def Window.bd (u : Window) := (u.ad ∧ u.high) ∨ (¬u.ad ∧ u.low)
def Window.atD (u : Window) := u.ad ∧ u.high
def Window.nonD (u : Window) := ¬u.ad ∨ u.low
def Window.prevC (u : Window) := u.ad ∧ ((u.near ∧ u.backH) ∨ (¬u.near ∧ u.backL))
def Window.prevA (u : Window) := u.ad ∧ ((u.near ∧ u.backL) ∨ (¬u.near ∧ u.backH))
def Window.prevBC (u : Window) := u.prevC ∨ (¬u.ad ∧ u.backH)
def Window.prevAD (u : Window) := u.prevA ∨ (¬u.ad ∧ u.backL)
def Window.prevNonC (u : Window) := ¬u.ad ∨ u.prevA

def Gate.good (x : Gate) :=
  x.left.overlap ∧ x.right.good ∧
  (x.left.atD → x.right.prevNonC) ∧ (x.right.prevC → x.left.nonD) ∧
  (x.right.d → x.left.prevNonC) ∧ (x.left.prevC → x.right.nonD)

def Gate.next (x y : Gate) :=
  x.left.link y.left ∧ x.right.link y.right ∧
  (¬x.left.bd → ¬x.right.prevAD → (y.left.ac → y.right.prevAD) ∧ (y.right.prevBC → y.left.bd)) ∧
  (¬x.left.ac → ¬x.right.prevBC → (y.left.bd → y.right.prevBC) ∧ (y.right.prevAD → y.left.ac)) ∧
  (¬x.right.bd → ¬x.left.prevAD → (y.right.ac → y.left.prevAD) ∧ (y.left.prevBC → y.right.bd)) ∧
  (¬x.right.ac → ¬x.left.prevBC → (y.right.bd → y.left.prevBC) ∧ (y.left.prevAD → y.right.ac))

def Gate.third (x y z : Gate) :=
  (¬x.left.atD → ¬x.right.prevC → ¬y.left.atD → ¬y.right.prevC →
    (z.left.nonD → z.right.prevC) ∧ (z.right.prevNonC → z.left.atD)) ∧
  (¬x.right.d → ¬x.left.prevC → ¬y.right.d → ¬y.left.prevC →
    (z.right.nonD → z.left.prevC) ∧ (z.left.prevNonC → z.right.d))

def Gate.step (x y z : Gate) := x.good ∧ x.next y ∧ y.next x ∧ x.third y z

def Gate.triangle (x y z : Gate) :=
  x.step y z ∧ y.step z x ∧ z.step x y ∧
  Window.mixed x.left y.left z.left ∧ Frame.mixed x.right y.right z.right

theorem Gate.rot (h : x.triangle y z) : y.triangle z x := by
  refine ⟨h.2.1,h.2.2.1,h.1,?_⟩
  have := h.2.2.2
  unfold Window.mixed Frame.mixed at *
  grind only

theorem Gate.symm (h : x.triangle y z) : y.triangle x z := by
  simp only [triangle,step,third,Window.mixed,Frame.mixed] at *
  grind only

/-! 端点类别。外侧 AD 上的四种单列固定情形另外记下。 -/

def Window.la (u : Window) := u.ad ∧ ¬u.near ∧ ¬u.high ∧ ¬u.backH
def Window.ld (u : Window) := u.ad ∧ ¬u.near ∧ ¬u.low ∧ ¬u.backL
def Window.lb (u : Window) := ¬u.ad ∧ ¬u.high ∧ ¬u.backH
def Window.lc (u : Window) := ¬u.ad ∧ ¬u.low ∧ ¬u.backL
def Window.ra (u : Window) :=
  u.near ∧ ((u.ad ∧ (¬u.high ∨ ¬u.backH)) ∨ (¬u.ad ∧ u.opened))
def Window.rd (u : Window) :=
  (u.ad ∧ u.near ∧ (¬u.low ∨ ¬u.backL)) ∨ (¬u.ad ∧ ¬u.near ∧ u.opened)
def Window.outA (u : Window) := u.ad ∧ ¬u.near ∧ ¬u.high ∧ u.backH
def Window.outD (u : Window) := u.ad ∧ ¬u.near ∧ ¬u.low ∧ u.backL
def Window.inA (u : Window) := u.ad ∧ ¬u.near ∧ u.high ∧ ¬u.backH
def Window.inD (u : Window) := u.ad ∧ ¬u.near ∧ u.low ∧ ¬u.backL

/-- 十四个直积取并。只需知道起点、终点是否分别落入相应的两列。 -/
def Gate.mark (x y : Gate) :=
  ((x.left.lc ∧ x.right.la) ∧
    ((y.left.lb ∧ y.right.lc) ∨
       (y.left.inD ∧ y.right.ld) ∨
       (y.left.inA ∧ y.right.lb) ∨
       (y.left.ra ∧ y.right.ld) ∨
       (y.left.rd ∧ y.right.lb))) ∨
  ((x.left.rd ∧ x.right.rd) ∧
    ((y.left.la ∧ y.right.la) ∨
       (y.left.ld ∧ y.right.rd))) ∨
  (((x.left.la ∧ x.right.lb) ∨
       (x.left.la ∧ x.right.ra) ∨
       (x.left.ld ∧ x.right.lc) ∨
       (x.left.ld ∧ x.right.ra)) ∧
    ((y.left.lb ∧ y.right.lb) ∨
       (y.left.lb ∧ y.right.lc) ∨
       (y.left.lb ∧ y.right.ra) ∨
       (y.left.lc ∧ y.right.rd) ∨
       (y.left.ld ∧ y.right.lb))) ∨
  ((x.left.la ∧ x.right.lc) ∧
    ((y.left.lb ∧ y.right.rd) ∨
       (y.left.lc ∧ y.right.lb) ∨
       (y.left.ld ∧ y.right.ra) ∨
       (y.left.rd ∧ y.right.lb) ∨
       (y.left.rd ∧ y.right.rd))) ∨
  ((x.left.ld ∧ x.right.ld) ∧
    ((y.left.la ∧ y.right.la) ∨
       (y.left.lb ∧ y.right.lc) ∨
       (y.left.lc ∧ y.right.lb))) ∨
  (((x.left.inD ∧ x.right.ld) ∨
       (x.left.rd ∧ x.right.la)) ∧
    ((y.left.lc ∧ y.right.lb) ∨
       (y.left.inD ∧ y.right.lb) ∨
       (y.left.inA ∧ y.right.lc) ∨
       (y.left.rd ∧ y.right.lb))) ∨
  ((x.left.outA ∧ x.right.la) ∧
    ((y.left.lb ∧ y.right.lb) ∨
       (y.left.lb ∧ y.right.ld) ∨
       (y.left.lc ∧ y.right.lb) ∨
       (y.left.outD ∧ y.right.lc) ∨
       (y.left.rd ∧ y.right.lb) ∨
       (y.left.rd ∧ y.right.ld))) ∨
  ((x.left.rd ∧ x.right.ld) ∧
    ((y.left.inD ∧ y.right.lb) ∨
       (y.left.inA ∧ y.right.lc))) ∨
  (((x.left.lb ∧ x.right.la) ∨
       (x.left.lc ∧ x.right.ld)) ∧
    ((y.left.inD ∧ y.right.lb) ∨
       (y.left.outA ∧ y.right.lb) ∨
       (y.left.outD ∧ y.right.lc) ∨
       (y.left.inA ∧ y.right.lc) ∨
       (y.left.ra ∧ y.right.lb) ∨
       (y.left.rd ∧ y.right.lc))) ∨
  (((x.left.outA ∧ x.right.lc) ∨
       (x.left.outA ∧ x.right.rd) ∨
       (x.left.outD ∧ x.right.lb) ∨
       (x.left.outD ∧ x.right.rd)) ∧
    ((y.left.rd ∧ y.right.la) ∨
       (y.left.rd ∧ y.right.ld))) ∨
  (((x.left.rd ∧ x.right.lc) ∨
       (x.left.rd ∧ x.right.rd)) ∧
    ((y.left.ld ∧ y.right.lb) ∨
       (y.left.rd ∧ y.right.ld))) ∨
  (((x.left.la ∧ x.right.la) ∨
       (x.left.lc ∧ x.right.ld) ∨
       (x.left.ra ∧ x.right.la)) ∧
    (y.left.lb ∧ y.right.lb)) ∨
  (((x.left.lb ∧ x.right.la) ∨
       (x.left.ra ∧ x.right.la) ∨
       (x.left.ra ∧ x.right.ld)) ∧
    ((y.left.lc ∧ y.right.lb) ∨
       (y.left.ra ∧ y.right.lb) ∨
       (y.left.rd ∧ y.right.lc))) ∨
  ((x.left.ra ∧ x.right.la) ∧
    (y.left.lb ∧ y.right.ld))

def Gate.follows (x y z : Gate) :=
  (x.mark z ∨ z.mark y) ∧ ¬ (x.mark z ∧ z.mark y) ∧
    ¬ y.mark x ∧ ¬ y.mark z ∧ ¬ z.mark x

theorem Window.expand {a b c d e f : Prop}
    (h : (u.ad ↔ a) ∧ (u.near ↔ b) ∧ (u.low ↔ c) ∧ (u.high ↔ d) ∧
      (u.backL ↔ e) ∧ (u.backH ↔ f)) : u = ⟨a,b,c,d,e,f⟩ := by
  cases u
  simp only [Window.mk.injEq]
  exact ⟨propext h.1,propext h.2.1,propext h.2.2.1,propext h.2.2.2.1,
    propext h.2.2.2.2.1,propext h.2.2.2.2.2⟩

theorem Window.la_at (k : u.la) (_g : u.overlap) :
    u = ⟨True,False,True,False,True,False⟩ := by
  apply Window.expand
  unfold la at k
  unfold overlap at _g
  grind only

theorem Window.ld_at (k : u.ld) (_g : u.overlap) :
    u = ⟨True,False,False,True,False,True⟩ := by
  apply Window.expand
  unfold ld at k
  unfold overlap at _g
  grind only

theorem Window.lb_at (k : u.lb) (_g : u.overlap) :
    u = ⟨False,u.near,True,False,True,False⟩ := by
  apply Window.expand
  unfold lb at k
  unfold overlap at _g
  grind only

theorem Window.lc_at (k : u.lc) (_g : u.overlap) :
    u = ⟨False,u.near,False,True,False,True⟩ := by
  apply Window.expand
  unfold lc at k
  unfold overlap at _g
  grind only

theorem Window.ra_at (k : u.ra) (_g : u.overlap) :
    u = ⟨u.ad,True,u.low,u.high,u.backL,u.backH⟩ := by
  apply Window.expand
  unfold ra at k
  unfold overlap at _g
  grind only

theorem Window.rd_at (k : u.rd) (_g : u.overlap) :
    u = ⟨u.ad,u.ad,u.low,u.high,u.backL,u.backH⟩ := by
  apply Window.expand
  unfold rd at k
  unfold overlap at _g
  grind only

theorem Window.outA_at (k : u.outA) (_g : u.overlap) :
    u = ⟨True,False,True,False,True,True⟩ := by
  apply Window.expand
  unfold outA at k
  unfold overlap at _g
  grind only

theorem Window.outD_at (k : u.outD) (_g : u.overlap) :
    u = ⟨True,False,False,True,True,True⟩ := by
  apply Window.expand
  unfold outD at k
  unfold overlap at _g
  grind only

theorem Window.inA_at (k : u.inA) (_g : u.overlap) :
    u = ⟨True,False,True,True,True,False⟩ := by
  apply Window.expand
  unfold inA at k
  unfold overlap at _g
  grind only

theorem Window.inD_at (k : u.inD) (_g : u.overlap) :
    u = ⟨True,False,True,True,False,True⟩ := by
  apply Window.expand
  unfold inD at k
  unfold overlap at _g
  grind only

theorem Gate.replaceEnds {a c : Window} {b d : Frame} (h : x.triangle y z)
    (m : x.left = a) (n : x.right = b) (i : y.left = c) (j : y.right = d)
    (k : Gate.triangle ⟨a,b⟩ ⟨c,d⟩ z → Gate.follows ⟨a,b⟩ ⟨c,d⟩ z) :
    x.follows y z := by
  subst a b c d
  exact k h


end Xinghan.Joint
