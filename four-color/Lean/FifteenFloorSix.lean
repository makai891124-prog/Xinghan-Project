import FifteenFloorThree

/-!
只问一条边时，让三对相对面全都不同，同时让这条边两侧相同，得到六份旧记忆。任意更强的二值题也会在同一侧留下至少三人。
-/
namespace Xinghan.Marked.Listen.Hear.Floor

open Q DASFoundations Tree Fee Faces

variable {g h d b c : Event} {x y z : State} {s : Physical} {p q : Probe}
variable {n m : Nat} {v w : Face} {F G : Paint} {e : Border} {l : List Border}
variable {a b' c' t : Border} {i j : P}

def diagonal (v : P → Bool) : Paint := fun b => v b.1 ^^ b.2

theorem six_people (v : P → Bool) : cards (people (diagonal v))=6 := by
  apply count_three
  intro i
  simp [mixed,diagonal]

theorem sixth (e : Border) :
    ∃ v : P → Bool, Silent (diagonal v) [e] := by
  let v := fun i => if i=e.left.1 then e.left.2 else e.right.2
  refine ⟨v,?_⟩
  intro t m
  rw [List.mem_singleton.mp m]
  simp [Border.read,diagonal,v,(arms e).symm]

theorem after_one (t : l.length≤1) : Pack (remain l) 6 := by
  obtain ⟨v,u⟩ : ∃ v : P → Bool, Silent (diagonal v) l := by
    match l with
    | [] => exact ⟨fun _ => false,by simp [Silent]⟩
    | [e] => exact sixth e
    | _::_::_ => simp at t
  exact ⟨_,behind u,price_field _,by rw [six_people]; exact Int.le_refl _⟩

theorem one_left (t : l.length≤1) (e : exact (remain l) s) : 12≤worst fee s :=
  pack_price (n:=2) e (after_one t) (by decide)

theorem many {h : Event} (a : State) (t : 6≤cards h) :
    ∃ z : Bool,3≤cards (branch h a z) := by
  rw [divided h a] at t
  by_cases u : 3≤cards (branch h a true)
  · exact ⟨true,u⟩
  exact ⟨false,by omega⟩

theorem two_sixes {t : Bool} (x : State) (a : Holds h g) (b : Holds d g)
    (u : Costly 4 h) (v : Costly 4 d) (k : Apart h d)
    (i : 3≤cards (branch h x t)) (j : 3≤cards (branch d x t)) :
    Tied (branch g x t) :=
  ⟨_,_,follow a _ _,follow b _ _,avoid k _ _,costly_sub u _ _,costly_sub v _ _,i,by omega⟩

theorem anchor {f g : P → Bool} (t : f i=g i) (a : f j≠g j) :
    Apart (people (diagonal f)) (people (diagonal g)) := by
  intro x u v
  obtain ⟨z,b⟩ := only_flip (lives.mp u) (lives.mp v)
  have m := b (i,false)
  have n := b (j,false)
  simp [diagonal,t] at m n
  have h : z=false := by revert m; cases g i <;> cases z <;> decide
  exact a (by rw [n,h];simp)

end Xinghan.Marked.Listen.Hear.Floor
