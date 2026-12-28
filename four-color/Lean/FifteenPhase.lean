import Std

/-!
四元素域的两个角色。P 是模三指数，Q 是 0 加三个单位。
非零元素写成 ω^i，乘法加指数，加法按两根独立的二进位独立相加。
全部小表只涉及三个指数和四个域元素，和输入图的大小无关。
-/

namespace Xinghan.Marked

inductive P where
  | z | a | b
  deriving DecidableEq, Repr, Inhabited

def P.plus : P → P → P
  | .z, x => x
  | .a, .z => .a
  | .a, .a => .b
  | .a, .b => .z
  | .b, .z => .b
  | .b, .a => .z
  | .b, .b => .a

def P.opp : P → P
  | .z => .z
  | .a => .b
  | .b => .a

def P.times : P → P → P
  | .z, _ => .z
  | .a, x => x
  | .b, x => x.opp

instance : Add P := ⟨P.plus⟩
instance : Neg P := ⟨P.opp⟩
instance : Mul P := ⟨P.times⟩

def dots : P → Nat
  | .z => 0
  | .a => 1
  | .b => 2

@[simp]
theorem pz (x : P) : .z + x = x := by cases x <;> rfl
@[simp]
theorem zp (x : P) : x + .z = x := by cases x <;> rfl
@[simp]
theorem pn (x : P) : x + -x = .z := by cases x <;> rfl
@[simp]
theorem np (x : P) : -x + x = .z := by cases x <;> rfl
@[simp]
theorem pp (x : P) : x + x = -x := by cases x <;> rfl
@[simp]
theorem nn (x : P) : - -x = x := by cases x <;> rfl
@[simp]
theorem ztimes (x : P) : P.z * x = .z := rfl
@[simp]
theorem atimes (x : P) : P.a * x = x := rfl
@[simp]
theorem btimes (x : P) : P.b * x = -x := rfl
@[simp]
theorem timesz (x : P) : x * .z = .z := by cases x <;> rfl
@[simp]
theorem timesa (x : P) : x * .a = x := by cases x <;> rfl
@[simp]
theorem timesb (x : P) : x * .b = -x := by cases x <;> rfl

theorem addp (x y : P) : x + y = y + x := by cases x <;> cases y <;> rfl
theorem assocp (x y t : P) : x + y + t = x + (y + t) := by
  cases x <;> cases y <;> cases t <;> rfl

theorem twist (w x y t : P) : w + x + (y + t) = w + y + (x + t) := by
  rw [assocp,← assocp x,addp x y,assocp y,← assocp]

theorem invp (x y : P) : -(x + y) = -x + -y := by cases x <;> cases y <;> rfl
theorem timesp (x y : P) : x * y = y * x := by cases x <;> cases y <;> rfl
theorem distp (x y t : P) : (x+y)*t = x*t + y*t := by
  cases x <;> cases y <;> cases t <;> rfl

theorem distpr (x y t : P) : x*(y+t) = x*y + x*t := by
  rw [timesp x,distp,timesp x y,timesp x t]

theorem negmul (x y : P) : -x * y = -(x*y) := by cases x <;> cases y <;> rfl

theorem cancelp (x y : P) : x + -y = .z ↔ x = y := by cases x <;> cases y <;> decide

theorem dot_bound (x : P) : dots x < 3 := by cases x <;> decide

inductive Q where
  | dark
  | exp (i : P)
  deriving DecidableEq, Repr, Inhabited

open Q

def Q.plus : Q → Q → Q
  | .dark, x => x
  | x, .dark => x
  | .exp i, .exp j => if i = j then .dark else .exp (-(i+j))

def Q.times : Q → Q → Q
  | .exp i, .exp j => .exp (i+j)
  | _, _ => .dark

instance : Add Q := ⟨Q.plus⟩
instance : Mul Q := ⟨Q.times⟩
instance : Zero Q := ⟨.dark⟩
instance : One Q := ⟨.exp .z⟩

def bits : Q → Bool × Bool
  | .dark => (false,false)
  | .exp .z => (true,false)
  | .exp .a => (false,true)
  | .exp .b => (true,true)

theorem exp_add (x y : P) : exp (x+y) = exp x * exp y := rfl
theorem exp_nz (x : P) : exp x ≠ 0 := by intro h; cases h
theorem one_nz : (1:Q) ≠ 0 := exp_nz .z

theorem qbits (x y : Q) : bits (x+y) = (xor (bits x).1 (bits y).1, xor (bits x).2 (bits y).2) := by
  rcases x with _|(_|_|_) <;> rcases y with _|(_|_|_) <;> rfl

theorem bits_inj {x y : Q} (h : bits x = bits y) : x = y := by
  rcases x with _|(_|_|_) <;> rcases y with _|(_|_|_) <;> first | rfl | cases h

@[simp]
theorem add0 (x : Q) : x + 0 = x := by cases x <;> rfl
@[simp]
theorem zero_add (x : Q) : 0 + x = x := by cases x <;> rfl
@[simp]
theorem doubleQ (x : Q) : x + x = 0 := by rcases x with _|(_|_|_) <;> rfl
@[simp]
theorem mul0 (x : Q) : x * 0 = 0 := by cases x <;> rfl
@[simp]
theorem zero_mul (x : Q) : 0 * x = 0 := by cases x <;> rfl
@[simp]
theorem mul1 (x : Q) : x * 1 = x := by rcases x with _|(_|_|_) <;> rfl
@[simp]
theorem one_mul (x : Q) : 1 * x = x := by cases x <;> rfl

theorem plusQ (x y : Q) : x+y = y+x := by
  rcases x with _|(_|_|_) <;> rcases y with _|(_|_|_) <;> rfl

theorem assocQ (x y z : Q) : x+y+z = x+(y+z) := by
  rcases x with _|(_|_|_) <;> rcases y with _|(_|_|_) <;> rcases z with _|(_|_|_) <;> rfl

theorem prodQ (x y : Q) : x*y = y*x := by
  rcases x with _|(_|_|_) <;> rcases y with _|(_|_|_) <;> rfl

theorem massoc (x y z : Q) : x*y*z = x*(y*z) := by
  rcases x with _|(_|_|_) <;> rcases y with _|(_|_|_) <;> rcases z with _|(_|_|_) <;> rfl

theorem spread (x y z : Q) : (x+y)*z = x*z + y*z := by
  rcases x with _|(_|_|_) <;> rcases y with _|(_|_|_) <;> rcases z with _|(_|_|_) <;> rfl

theorem splash (x y z : Q) : x*(y+z) = x*y + x*z := by
  rw [prodQ x,spread,prodQ x y,prodQ x z]

theorem swapAdd (w x y z : Q) : w+x+(y+z) = w+y+(x+z) := by
  rw [assocQ,← assocQ x,plusQ x y,assocQ y,← assocQ]

theorem swapMul (w x y z : Q) : w*x*(y*z) = w*y*(x*z) := by
  rw [massoc,← massoc x,prodQ x y,massoc y,← massoc]

theorem unitQ (x : Q) (h : x ≠ 0) : ∃ y, x*y = 1 := by
  cases x with
  | dark => exact False.elim (h rfl)
  | exp i => exact ⟨exp (-i),by rw [← exp_add, pn]; rfl⟩

theorem add_eq_dark (x y : Q) : x + y = 0 ↔ x = y := by
  rcases x with _|(_|_|_) <;> rcases y with _|(_|_|_) <;> decide

theorem square_exp (i : P) : exp i * exp i = exp (-i) := by rw [← exp_add,pp]

theorem three (i : P) : 1 + exp i + exp (-i) = if i = .z then 1 else 0 := by
  cases i <;> rfl

theorem two (i : P) (h : i ≠ .z) : exp i + exp (-i) = 1 := by
  cases i <;> first | rfl | exact False.elim (h rfl)

end Xinghan.Marked
