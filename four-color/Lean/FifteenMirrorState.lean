import FifteenMirrorSharp

/-!
空段、全阻、可过两路、可过一路。每加入一条读数，更新这一份有限记录，三步以内能实现每种记录。
-/
namespace Xinghan.Marked.Mirror

open Q

variable {i j k x y t : P} {s r u v w : List P}

inductive Mark where
  | unit
  | void
  | two (i : P) (odd : Bool)
  | one (x y : P)
  deriving DecidableEq, Repr

def act : Mark → P → Option P
  | .unit, x => some x
  | .void, _ => none
  | .two i odd, x => if x=i then none else some (if odd then -(i+x) else x)
  | .one i j, x => if x=i then some j else none

def before (i : P) : Mark → Mark
  | .unit => .two i true
  | .void => .void
  | .two j odd =>
      if i=j then .two i (!odd)
      else .one j (if odd then i else -(i+j))
  | .one x y => if i=x then .void else .one (-(i+x)) y

theorem before_act (i : P) (d : Mark) (x : P) :
    act (before i d) x=(turn i x).bind (act d) := by
  cases d with
  | unit => cases i <;> cases x <;> rfl
  | void => cases i <;> cases x <;> rfl
  | two j odd => cases odd <;> cases i <;> cases j <;> cases x <;> rfl
  | one j y => cases i <;> cases j <;> cases x <;> rfl

def record : List P → Mark
  | [] => .unit
  | i::s => before i (record s)

theorem record_eq (s : List P) : act (record s)=run s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    funext x
    rw [record,before_act,ih,run]

def sample : Mark → List P
  | .unit => []
  | .void => [.z,.a,.z]
  | .two i odd => if odd then [i] else [i,i]
  | .one x y => gate x y

theorem realized (d : Mark) : record (sample d)=d := by
  cases d with
  | unit | void => rfl
  | two i odd => cases i <;> cases odd <;> rfl
  | one i j => cases i <;> cases j <;> rfl

theorem short_sample (d : Mark) : (sample d).length≤3 := by
  cases d with
  | unit | void => decide
  | two _ odd => cases odd <;> simp [sample]
  | one i j => exact gate_len ..

end Xinghan.Marked.Mirror
