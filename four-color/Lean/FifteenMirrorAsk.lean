import FifteenMirrorJoin

/-!
一次提问是复制原段并续上一段，观察整条环能否闭合。任何续段都能改成至多三步的样本。
-/
namespace Xinghan.Marked.Mirror

open Q

variable {i j k x y t : P} {s r u v w : List P}
variable {d e : Mark}

def query (d : Mark) : Mark → Bool
  | .void => false
  | .unit => Bin d .z .z || Bin d .a .a || Bin d .b .b
  | .one i j => Bin d j i
  | .two i p =>
    let u := i+.a
    let v := i+.b
    if p then Bin d u v || Bin d v u else Bin d u u || Bin d v v

theorem as_path : Bin d i j=true ↔ act d i=some j := by simp [Bin]

theorem path_two (i x y : P) (p : Bool) :
    act (.two i p) x=some y ↔
      (x=i+.a ∧ y=(if p then i+.b else i+.a)) ∨
      (x=i+.b ∧ y=(if p then i+.a else i+.b)) := by
  cases i <;> cases x <;> cases y <;> cases p <;> decide

theorem ask_unit : query d .unit=true ↔ collect d .unit := by
  simp only [query,Bool.or_eq_true,as_path]
  constructor
  · rintro ((h|h)|h)
    · exact ⟨_,_,h,rfl⟩
    · exact ⟨_,_,h,rfl⟩
    exact ⟨_,_,h,rfl⟩
  rintro ⟨i,j,h,t⟩
  change some j=some i at t
  cases t
  cases i
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr h

theorem ask_two (i : P) (p : Bool) : query d (.two i p)=true ↔ collect d (.two i p) := by
  cases p <;> simp only [query,Bool.false_eq_true,ite_false,ite_true,Bool.or_eq_true,as_path]
  · constructor
    · rintro (h|h)
      · exact ⟨_,_,h,(path_two ..).mpr (.inl ⟨rfl,rfl⟩)⟩
      exact ⟨_,_,h,(path_two ..).mpr (.inr ⟨rfl,rfl⟩)⟩
    rintro ⟨j,k,h,t⟩
    rcases (path_two ..).mp t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl h
    exact .inr h
  constructor
  · rintro (h|h)
    · exact ⟨_,_,h,(path_two ..).mpr (.inr ⟨rfl,rfl⟩)⟩
    exact ⟨_,_,h,(path_two ..).mpr (.inl ⟨rfl,rfl⟩)⟩
  rintro ⟨j,k,h,t⟩
  rcases (path_two ..).mp t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inr h
  exact .inl h

theorem specification (d e : Mark) : query d e=true ↔ collect d e := by
  cases e with
  | void => simp [query,collect,act]
  | one i j => exact (probe (d:=d) (x:=j) (y:=i)).symm
  | unit => exact ask_unit
  | two i p => exact ask_two i p

theorem measurement (s : List P) (e : Mark) :
    query (record s) e=true ↔ Returns (s++sample e) := by
  rw [specification,reads,realized]

end Xinghan.Marked.Mirror
