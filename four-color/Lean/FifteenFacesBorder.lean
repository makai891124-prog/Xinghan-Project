import FifteenFacesView

/-!
沿一条边加一点，恰好问相邻两个面的二值是否不同。将十二道单点题写成三组、每组两对面的四种邻接。
-/
namespace Xinghan.Marked.Listen.Hear.Faces

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P} {z : Bool}
variable {p q : Probe} {g : Event} {s : Physical} {n : Nat}
variable {F G : Paint}


structure Border where
  arm : P
  first : Bool
  last : Bool
  deriving DecidableEq, Repr

def Border.left (e : Border) : Face := (turn e.arm,e.first)
def Border.right (e : Border) : Face := (turn (turn e.arm),e.last)
def Border.read (e : Border) (F : Paint) := F e.left ^^ F e.right

theorem arms (e : Border) : e.left.1≠e.right.1 := (orbit e.arm).2.2

def color (i j : P) (b : Bool) := if b then -(i+j) else i

def label (e : Border) := assemble (fun k =>
    if k=turn e.arm then color e.arm k e.first
    else if k=turn (turn e.arm) then color e.arm k e.last else e.arm) e.arm

theorem label_order (e : Border) (x : State) :
    measure (label e) x =
      (side e.arm x.core ^^ (side e.arm (axis x e.arm) ^^
      (side (color e.arm e.left.1 e.first) (axis x e.left.1) ^^
       side (color e.arm e.right.1 e.last) (axis x e.right.1)))) := by
  obtain ⟨i,u,v⟩ := e
  cases i <;>
    simp only [measure,label,assemble,Border.left,Border.right,axis,turn,
      reduceCtorEq,ite_false,ite_true,Bool.xor_assoc,Bool.xor_comm]

theorem flip_color (h : i≠j) (u : Bool) (r : P) :
    side (color i j u) r=(side i r ^^ (u && side j r)) := by
  have z : Fee.Flip i j (-(i+j)) := by
    revert h;cases i <;> cases j <;> unfold Fee.Flip <;> decide
  cases u with
  | false => simp [color]
  | true => simp [color,two_sides z]

theorem relation (e : Border) (x : State) :
    measure (label e) x =
    (whole x e.arm ^^ ((e.first && side e.left.1 (axis x e.left.1)) ^^
      (e.last && side e.right.1 (axis x e.right.1)))) := by
  have h := orbit e.arm
  rw [label_order]
  simp only [Border.left,Border.right]
  rw [flip_color h.1,flip_color h.2.1,tally h]
  simp only [Bool.xor_assoc,Bool.xor_left_comm]

theorem choose (F : Paint) (i : P) (b : Bool) :
    F (i,b)=(F (i,false) ^^ (b && mixed F i)) := by
  cases b <;> simp [mixed]

theorem edge_read (e : Border) (h : Shows F x) :
    lamp (label e) x=e.read F := by
  rw [same_group (q:=label e) h.1.symm,relation,h.2.2,h.2.1,h.2.1]
  unfold Border.read Border.left Border.right
  rw [choose F _ e.first,choose F _ e.last]
  simp only [across,Bool.xor_assoc,Bool.xor_left_comm]

end Xinghan.Marked.Listen.Hear.Faces
