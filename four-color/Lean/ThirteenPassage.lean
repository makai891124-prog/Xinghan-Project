import ThirteenWindow

/-!
# 一个方向两端同时覆盖，另一方向只要求能走

两端都使用 Window，左端出发列含返回列，右端到达列含出发列。
包含关系按 r 侧校正后的方向读取。只使用非空、邻接和时间关系。
-/

namespace Xinghan.Joint
open Classical

structure Passage where
  left : Window
  right : Window

variable {x y z : Passage}

def Window.wideOut (u : Window) := (u.backL → u.low) ∧ (u.backH → u.high)
def Window.wideIn (u : Window) := (u.low → u.backL) ∧ (u.high → u.backH)

def Passage.good (x : Passage) :=
  x.left.overlap ∧ x.right.overlap ∧ x.left.wideOut ∧ x.right.wideIn ∧
  (x.left.atD → x.right.prevNonC) ∧ (x.right.prevC → x.left.nonD) ∧
  (x.right.atD → x.left.prevNonC) ∧ (x.left.prevC → x.right.nonD)

def Passage.next (x y : Passage) :=
  x.left.link y.left ∧ x.right.link y.right ∧
  (¬x.left.bd → ¬x.right.prevAD → (y.left.ac → y.right.prevAD) ∧ (y.right.prevBC → y.left.bd)) ∧
  (¬x.left.ac → ¬x.right.prevBC → (y.left.bd → y.right.prevBC) ∧ (y.right.prevAD → y.left.ac)) ∧
  (¬x.right.bd → ¬x.left.prevAD → (y.right.ac → y.left.prevAD) ∧ (y.left.prevBC → y.right.bd)) ∧
  (¬x.right.ac → ¬x.left.prevBC → (y.right.bd → y.left.prevBC) ∧ (y.left.prevAD → y.right.ac))

def Passage.third (x y z : Passage) :=
  (¬x.left.atD → ¬x.right.prevC → ¬y.left.atD → ¬y.right.prevC →
    (z.left.nonD → z.right.prevC) ∧ (z.right.prevNonC → z.left.atD)) ∧
  (¬x.right.atD → ¬x.left.prevC → ¬y.right.atD → ¬y.left.prevC →
    (z.right.nonD → z.left.prevC) ∧ (z.left.prevNonC → z.right.atD))

def Passage.step (x y z : Passage) := x.good ∧ x.next y ∧ y.next x ∧ x.third y z

def Passage.triangle (x y z : Passage) :=
  x.step y z ∧ y.step z x ∧ z.step x y ∧
  Window.mixed x.left y.left z.left ∧ Window.mixed x.right y.right z.right

theorem Passage.rot (h : x.triangle y z) : y.triangle z x := by
  refine ⟨h.2.1,h.2.2.1,h.1,?_⟩
  have := h.2.2.2
  unfold Window.mixed at *
  grind only

theorem Passage.symm (h : x.triangle y z) : y.triangle x z := by
  simp only [triangle,step,third,Window.mixed] at *
  grind only

/-- 用十七个直积写出同一个有向标记。 -/
def Passage.mark (x y : Passage) :=
  (((x.left.rd ∧ x.right.outA) ∨
      (x.left.rd ∧ x.right.outD) ∨
      (x.left.rd ∧ x.right.ra) ∨
      (x.left.rd ∧ x.right.rd)) ∧
    (y.left.la ∧ y.right.lc)) ∨
  (((x.left.la ∧ x.right.rd) ∨
      (x.left.ld ∧ x.right.ld)) ∧
    ((y.left.la ∧ y.right.la) ∨
      (y.left.rd ∧ y.right.rd))) ∨
  (((x.left.ra ∧ x.right.la) ∨
      (x.left.rd ∧ x.right.lc)) ∧
    (y.left.lb ∧ y.right.ld)) ∨
  (((x.left.lb ∧ x.right.lc) ∨
      (x.left.lc ∧ x.right.la) ∨
      (x.left.inA ∧ x.right.lb) ∨
      (x.left.rd ∧ x.right.la) ∨
      (x.left.rd ∧ x.right.lc)) ∧
    (y.left.inD ∧ y.right.ld)) ∨
  (((x.left.lb ∧ x.right.lc) ∨
      (x.left.ra ∧ x.right.lc) ∨
      (x.left.rd ∧ x.right.lb)) ∧
    ((y.left.ra ∧ y.right.la) ∨
      (y.left.ra ∧ y.right.ld))) ∨
  (((x.left.rd ∧ x.right.la) ∨
      (x.left.rd ∧ x.right.ld)) ∧
    ((y.left.inA ∧ y.right.lc) ∨
      (y.left.inA ∧ y.right.rd) ∨
      (y.left.inD ∧ y.right.lb) ∨
      (y.left.inD ∧ y.right.rd))) ∨
  ((x.left.lc ∧ x.right.lb) ∧
    ((y.left.la ∧ y.right.la) ∨
      (y.left.la ∧ y.right.outA) ∨
      (y.left.la ∧ y.right.ra) ∨
      (y.left.lb ∧ y.right.ld) ∨
      (y.left.ld ∧ y.right.lc))) ∨
  (((x.left.la ∧ x.right.lc) ∨
      (x.left.lc ∧ x.right.lb)) ∧
    (y.left.ld ∧ y.right.ra)) ∨
  (((x.left.la ∧ x.right.outA) ∨
      (x.left.la ∧ x.right.ra) ∨
      (x.left.lc ∧ x.right.outD) ∨
      (x.left.lc ∧ x.right.rd) ∨
      (x.left.rd ∧ x.right.lc) ∨
      (x.left.rd ∧ x.right.outA) ∨
      (x.left.rd ∧ x.right.outD) ∨
      (x.left.rd ∧ x.right.ra) ∨
      (x.left.rd ∧ x.right.rd)) ∧
    (y.left.ld ∧ y.right.lb)) ∨
  (((x.left.lb ∧ x.right.ld) ∨
      (x.left.lc ∧ x.right.la)) ∧
    ((y.left.lb ∧ y.right.rd) ∨
      (y.left.inA ∧ y.right.rd) ∨
      (y.left.inD ∧ y.right.rd) ∨
      (y.left.ra ∧ y.right.ld) ∨
      (y.left.ra ∧ y.right.rd) ∨
      (y.left.rd ∧ y.right.rd))) ∨
  ((x.left.lc ∧ x.right.lc) ∧
    ((y.left.la ∧ y.right.lb) ∨
      (y.left.lb ∧ y.right.la) ∨
      (y.left.ld ∧ y.right.ld) ∨
      (y.left.ld ∧ y.right.ra) ∨
      (y.left.inD ∧ y.right.ld) ∨
      (y.left.ra ∧ y.right.ld))) ∨
  (((x.left.lb ∧ x.right.outD) ∨
      (x.left.lc ∧ x.right.rd)) ∧
    ((y.left.la ∧ y.right.outA) ∨
      (y.left.ld ∧ y.right.rd))) ∨
  (((x.left.lb ∧ x.right.outD) ∨
      (x.left.lc ∧ x.right.outA)) ∧
    ((y.left.la ∧ y.right.lb) ∨
      (y.left.la ∧ y.right.rd) ∨
      (y.left.ld ∧ y.right.lc) ∨
      (y.left.ld ∧ y.right.rd))) ∨
  ((x.left.rd ∧ x.right.la) ∧
    ((y.left.rd ∧ y.right.lb) ∨
      (y.left.rd ∧ y.right.rd))) ∨
  (((x.left.lb ∧ x.right.rd) ∨
      (x.left.lc ∧ x.right.ra)) ∧
    ((y.left.la ∧ y.right.lb) ∨
      (y.left.la ∧ y.right.ra) ∨
      (y.left.ld ∧ y.right.lc) ∨
      (y.left.ld ∧ y.right.ra))) ∨
  (((x.left.inA ∧ x.right.lb) ∨
      (x.left.inD ∧ x.right.lc) ∨
      (x.left.ra ∧ x.right.lc) ∨
      (x.left.rd ∧ x.right.lb)) ∧
    ((y.left.lb ∧ y.right.la) ∨
      (y.left.lc ∧ y.right.ld))) ∨
  ((x.left.lb ∧ x.right.lc) ∧
    ((y.left.la ∧ y.right.la) ∨
      (y.left.lc ∧ y.right.ld) ∨
      (y.left.ld ∧ y.right.lb)))

def Passage.follows (x y z : Passage) :=
  (x.mark z ∨ z.mark y) ∧ ¬ (x.mark z ∧ z.mark y) ∧
    ¬ y.mark x ∧ ¬ y.mark z ∧ ¬ z.mark x

theorem Passage.replaceEnds {a b c d : Window} (h : x.triangle y z)
    (m : x.left = a) (n : x.right = b) (i : y.left = c) (j : y.right = d)
    (k : Passage.triangle ⟨a,b⟩ ⟨c,d⟩ z → Passage.follows ⟨a,b⟩ ⟨c,d⟩ z) :
    x.follows y z := by
  subst a b c d
  exact k h

end Xinghan.Joint
