import FifteenMeanRange

/-!
选择零、四、八号三问。四面必须同号，把这四面都调成零，另两面有两个未定的二值。没有使用旧表编号的分类表。
-/
namespace Xinghan.Marked.Listen.Hear.Mean

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}

abbrev u : Face := (.z,false)
abbrev w' : Face := (.z,true)

def stage := [rim 0,rim 4,rim 8]

def floorPaint (p q : Bool) : Paint
  | (.z,false) => p
  | (.z,true) => q
  | _ => false

theorem grounded (k : remain stage x=true) :
    ∃ p q,Shows (floorPaint p q) x := by
  obtain ⟨i,h⟩ := left_in.mp k
  let F := picture x
  have t : Shows F x := displays i
  have s (e : Border) (m : e∈stage) : F e.left=F e.right :=
    by apply by_xor;exact (edge_read e t).symm.trans (h _ m)
  have a : F (.b,false)=F (.a,false) := s (rim 0) (by simp [stage])
  have b : F (.b,true)=F (.a,false) := s (rim 4) (by simp [stage])
  have c : F (.b,false)=F (.a,true) := s (rim 8) (by simp [stage])
  refine ⟨F u ^^ F (.b,false),F w' ^^ F (.b,false),?_⟩
  have e : floorPaint (F u ^^ F (.b,false)) (F w' ^^ F (.b,false)) =
      fun v => F v ^^ F (.b,false) := by
    funext v
    rcases v with ⟨m,k⟩
    cases m <;> cases k <;> first | rfl | simp [floorPaint,← c,a,b]
  exact e.symm ▸ aux_flip t _

theorem none_here : ¬Shows (floorPaint false false) x := by
  intro a
  apply (detected _).mp ⟨x,a⟩
  refine ⟨false,?_⟩
  rintro ⟨i,v⟩
  cases i <;> cases v <;> rfl

theorem first_only : floorPaint true false=dot u := by
  funext v;rcases v with ⟨i,t⟩
  cases i <;> cases t <;> rfl

theorem second_only : floorPaint false true=dot w' := by
  funext v;rcases v with ⟨i,t⟩
  cases i <;> cases t <;> rfl

theorem joint : floorPaint true true=duo u w' := by
  funext v;rcases v with ⟨i,t⟩
  cases i <;> cases t <;> rfl

end Xinghan.Marked.Listen.Hear.Mean
