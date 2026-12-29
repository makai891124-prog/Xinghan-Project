import FifteenDiamondPlace

/-!
把所有非零点表写成二选一的局部方向和三选一的自由符号。每段省一坐标，再用全图省一坐标。
所有变量都取自这张图的编号，填表函数无需猜测一个颜色。
-/
namespace Xinghan.Marked.Diamond

open Q Side

variable {i j k n r : Nat} {b c d : Edge → P} {t x y : P}

/-- n+1 binary choices, and 4(n+1)+n free trits. The remaining values
    are forced by the local signed sums and the one global total. -/
structure Code (n : Nat) where
  clockwise : Fin (n+1) → Bool
  north : Fin (n+1) → P
  south : Fin (n+1) → P
  west : Fin (n+1) → P
  cross : Fin (n+1) → P
  wire : Fin n → P

def orientation (u : Bool) : P := if u then .a else .b

def decode (n : Nat) (d : Edge → P) : Code n where
  clockwise i := decide (turnSum i.val d = .a)
  north i := d (i.val,B)
  south i := d (i.val,C)
  west i := d (i.val,D)
  cross i := d (i.val,.Z)
  wire i := d (i.val+1,port)

def missing (u r g l : P) := u + (r + (g + -l))

theorem fill (u r g l : P) : missing u r g l + (-r + (-g+l)) = u := by
  unfold missing
  rw [assocp,assocp r,assocp g]
  have h : -l+(-r+(-g+l)) = -g + -r := by
    rw [addp (-g),← assocp (-r),addp (-r) l,assocp l,← assocp,np,pz,addp]
  rw [h,← assocp g,pn,pz,pn,zp]

theorem back (u r g l : P) : missing (u + (-r + (-g+l))) r g l = u := by
  have h := fill P.z r g l
  unfold missing at *
  rw [pz] at h
  rw [assocp u,addp (-r + (-g+l)),h,zp]

variable (w : Code n)

def partialMark (w : Code n) (e : Edge) : P :=
  if h : e.1 < n+1 then
    let i : Fin (n+1) := ⟨e.1,h⟩
    match e.2 with
    | A => missing (orientation (w.clockwise i)) (w.north i) (w.south i) (w.west i)
    | B => w.north i
    | C => w.south i
    | D => w.west i
    | .Z => w.cross i
    | port => if u : 0<e.1 then w.wire ⟨e.1-1,by omega⟩ else .z
  else .z

def encode (w : Code n) : Edge → P :=
  put (0,port) (-charge (roster (n+1)) (partialMark w)) (partialMark w)

theorem partial_empty (w : Code n) : partialMark w (0,port)=.z := by simp [partialMark]

theorem at_block (i : Fin (n+1)) :
    turnSum i.val (encode w) = orientation (w.clockwise i) := by
  rw [turn_eq]
  simp [encode,put,partialMark,i.isLt,fill]

theorem clean_code (w : Code n) : Clean (n+1) (encode w) := by
  intro i m
  rw [at_block w ⟨i,m⟩]
  unfold orientation
  split <;> decide

end Xinghan.Marked.Diamond
