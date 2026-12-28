import FifteenPhase

/-!
跨项目小实验。以下只谈带符号的八元数基元左乘。
位串的第一位权重为 1，第二位为 2，第三位为 4。
用 7 个布尔位表示完整的时间作用。这个模块独立于四色目标。
-/

namespace Xinghan.Marked

structure Trio where
  lo : Bool
  mid : Bool
  hi : Bool
  deriving DecidableEq, Repr

def e0 : Trio := ⟨false,false,false⟩
def e1 : Trio := ⟨true,false,false⟩
def e2 : Trio := ⟨false,true,false⟩
def e3 : Trio := ⟨true,true,false⟩
def e4 : Trio := ⟨false,false,true⟩
def e5 : Trio := ⟨true,false,true⟩
def e6 : Trio := ⟨false,true,true⟩
def e7 : Trio := ⟨true,true,true⟩

def ax (a b : Trio) : Trio := ⟨a.lo ^^ b.lo, a.mid ^^ b.mid, a.hi ^^ b.hi⟩
def dp (a b : Trio) : Bool := (a.lo && b.lo) ^^ (a.mid && b.mid) ^^ (a.hi && b.hi)
def gauge (a : Trio) : Bool := a.lo && a.mid && a.hi

@[simp]
theorem ax_zero (a : Trio) : ax a e0 = a := by simp [ax,e0]
@[simp]
theorem zero_ax (a : Trio) : ax e0 a = a := by simp [ax,e0]
@[simp]
theorem dp_zero (a : Trio) : dp a e0 = false := by simp [dp,e0]
@[simp]
theorem zero_dp (a : Trio) : dp e0 a = false := by simp [dp,e0]

theorem ax_assoc (a b c : Trio) : ax (ax a b) c = ax a (ax b c) := by
  simp only [ax,Bool.xor_assoc]

theorem dist_bit (a b c : Bool) : ((a ^^ b) && c) = ((a && c) ^^ (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem flip_xor (x y z : Bool) : (x ^^ (y ^^ z)) = (y ^^ (x ^^ z)) := by
  rw [← Bool.xor_assoc,Bool.xor_comm x y,Bool.xor_assoc]

theorem dp_add (a b c : Trio) : dp (ax a b) c = (dp a c ^^ dp b c) := by
  simp only [dp,ax,dist_bit]
  simp only [Bool.xor_assoc,flip_xor]

theorem dp_swap (a b : Trio) : dp a b = dp b a := by
  simp only [dp,Bool.and_comm]

theorem dp_right (a b c : Trio) : dp a (ax b c) = (dp a b ^^ dp a c) := by
  rw [dp_swap,dp_add,dp_swap b,dp_swap c]

theorem dp_separates {a b : Trio} (h : ∀ i, dp a i = dp b i) : a = b := by
  have x := h e1
  have y := h e2
  have z := h e4
  rcases a with ⟨i,j,k⟩
  rcases b with ⟨r,s,t⟩
  simp only [dp,e1,e2,e4,Bool.and_true,Bool.and_false,Bool.xor_false,Bool.false_xor] at x y z
  rw [x,y,z]

abbrev Signed := Trio × Bool

structure Op7 where
  move : Trio
  phase : Trio
  neg : Bool
  deriving DecidableEq, Repr

def act (p : Op7) (q : Signed) : Signed :=
  (ax p.move q.1, q.2 ^^ p.neg ^^ dp p.phase q.1)

def after (p q : Op7) : Op7 :=
  ⟨ax p.move q.move,ax p.phase q.phase,p.neg ^^ q.neg ^^ dp p.phase q.move⟩

def skip7 : Op7 := ⟨e0,e0,false⟩

theorem act_after (p q : Op7) (v : Signed) : act (after p q) v = act p (act q v) := by
  simp only [act,after,ax_assoc,dp_add,dp_right]
  apply Prod.ext
  · rfl
  simp only
  simp only [Bool.xor_assoc,Bool.xor_comm,flip_xor]

theorem act_faithful {p q : Op7} (h : ∀ v, act p v = act q v) : p = q := by
  rcases p with ⟨i,j,k⟩
  rcases q with ⟨r,s,t⟩
  have z := h (e0,false)
  simp [act] at z
  obtain ⟨rfl,rfl⟩ := z
  have a : j = s := by
    apply dp_separates
    intro x
    have e := congrArg Prod.snd (h (x,k))
    simpa [act] using e
  rw [a]

theorem after_assoc (p q r : Op7) : after (after p q) r = after p (after q r) := by
  apply act_faithful
  intro x
  simp only [act_after]

theorem act_skip (v : Signed) : act skip7 v = v := by simp [act,skip7]

theorem after_skip (p : Op7) : after p skip7 = p := by simp [after,skip7]

theorem skip_after (p : Op7) : after skip7 p = p := by simp [after,skip7]

def rephase (v : Signed) : Signed := (v.1,v.2 ^^ gauge v.1)

theorem rephase_twice (v : Signed) : rephase (rephase v) = v := by
  simp [rephase]

/-- Sign for the quaternion pair, obtained from the two lower doublings. -/
def sign2 (a b : Trio) : Bool :=
  (a.lo && b.lo) ^^ (a.mid && (b.mid ^^ b.lo))

/-- (a,b)(c,d) = (ac - conj(d)b, da + b conj(c)).
    On basis units only one term survives. Conjugating a lower imaginary unit flips its sign. -/
def sign3 (a b : Trio) : Bool :=
  (if b.hi then sign2 b a else sign2 a b) ^^ (a.hi && (b.hi ^^ (b.lo || b.mid)))

def basisMul (a b : Signed) : Signed :=
  (ax a.1 b.1, a.2 ^^ b.2 ^^ sign3 a.1 b.1)

/-- Rows of the three-bit phase mask in the stated convention. -/
def row7 : Trio → Trio
  | ⟨false,false,false⟩ => e0
  | ⟨true,false,false⟩ => e1
  | ⟨false,true,false⟩ => e3
  | ⟨true,true,false⟩ => e6
  | ⟨false,false,true⟩ => e7
  | ⟨true,false,true⟩ => e4
  | ⟨false,true,true⟩ => e5
  | ⟨true,true,true⟩ => e2

def left7 (i : Trio) : Op7 := ⟨i,row7 i,gauge i⟩

theorem rephase_sign (a b : Trio) :
    sign3 a b = (gauge b ^^ gauge a ^^ dp (row7 a) b ^^ gauge (ax a b)) := by
  rcases a with ⟨_|_,_|_,_|_⟩ <;> rcases b with ⟨_|_,_|_,_|_⟩ <;> rfl

theorem left_exact (a : Trio) (w : Signed) :
    basisMul (a,false) w = rephase (act (left7 a) (rephase w)) := by
  simp only [basisMul,rephase_sign,Bool.false_xor,act,left7,rephase,Bool.xor_assoc]

/-- The fixed example from the source convention. -/
theorem order_matters :
    basisMul (e1,false) (basisMul (e2,false) (e4,false)) = (e7,true) ∧
    basisMul (basisMul (e1,false) (e2,false)) (e4,false) = (e7,false) := ⟨rfl,rfl⟩

def run7 : List Trio → Signed → Signed
  | [], x => x
  | i::w, x => run7 w (basisMul (i,false) x)

def code7 : List Trio → Op7
  | [] => skip7
  | i::w => after (code7 w) (left7 i)

theorem run_exact (w : List Trio) (x : Signed) :
    run7 w x = rephase (act (code7 w) (rephase x)) := by
  induction w generalizing x with
  | nil => rw [run7,code7,act_skip,rephase_twice]
  | cons i w ih => rw [run7,code7,ih,left_exact,rephase_twice,act_after]

theorem code_append (l r : List Trio) : code7 (l++r) = after (code7 r) (code7 l) := by
  induction l with
  | nil => rw [List.nil_append,code7,after_skip]
  | cons a l ih => rw [List.cons_append,code7,code7,ih,after_assoc]

end Xinghan.Marked
