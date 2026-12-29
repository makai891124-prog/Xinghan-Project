import FifteenFloorRemain

/-!
只翻一个面留下二人。只翻两个相邻面留下三人。单面与相邻两面的记忆不交。
-/
namespace Xinghan.Marked.Listen.Hear.Floor

open Q DASFoundations Tree Fee Faces

variable {g h d b c : Event} {x y z : State} {s : Physical} {p q : Probe}
variable {n m : Nat} {v w : Face} {F G : Paint} {e : Border} {l : List Border}
variable {i j k : P}

def dot (v : Face) : Paint := fun w => decide (w=v)
def duo (v w : Face) := Faces.plus (dot v) (dot w)

theorem dot_mix (v : Face) (i : P) :
    mixed (dot v) i=decide (i=v.1) := by
  obtain ⟨j,b⟩ := v
  cases b <;> simp [mixed,dot]

theorem one_mixed (v : Face) : Along (dot v) v.1 := by
  constructor
  · simp [dot_mix]
  intro t f
  simp [dot_mix,f]

theorem one_across (v : Face) : across (dot v) v.1=false := by
  have h := Faces.orbit v.1
  have a (j : P) (y : v.1≠j) : dot v (j,false)=false :=
    decide_eq_false fun k => y (congrArg Prod.fst k.symm)
  rw [across,a _ h.1,a _ h.2.1];rfl

theorem dot_cards (v : Face) : cards (people (dot v))=2 := by
  rw [count_one (one_mixed v),one_across]; rfl

theorem duo_mix (v w : Face) (i : P) :
    mixed (duo v w) i=(decide (i=v.1) ^^ decide (i=w.1)) := by
  rw [← dot_mix,← dot_mix]
  simp only [mixed,duo,Faces.plus,Bool.xor_assoc,Bool.xor_left_comm]

theorem duo_cards (t : v.1≠w.1) : cards (people (duo v w))=3 := by
  obtain ⟨k,f⟩ := left_over t
  have d (i : P) := duo_mix v w i
  have a : mixed (duo v w) v.1=true := by simp [d,t]
  have b : mixed (duo v w) w.1=true := by simp [d,t.symm]
  rw [count_two f a b,d]
  simp [f.2.1.symm,f.2.2.symm]

theorem spread (t : v.1≠w.1) (u : Face) :
    Apart (people (duo v w)) (people (dot u)) := by
  by_cases h : v.1=u.1
  · apply different_mix (i:=w.1)
    simp [duo_mix,dot_mix,← h,t.symm]
  apply different_mix (i:=v.1)
  simp [duo_mix,dot_mix,t,h]

theorem twin_duo {a b : Face} (f : v≠a) (g : v≠b) (h : v≠w)
    (m : ∃ z : Face,z≠v ∧ z≠w ∧ z≠a ∧ z≠b) :
    Apart (people (duo v w)) (people (duo a b)) := by
  obtain ⟨z,j,k,q,r⟩ := m
  intro x p t
  have y : Apart (people (duo a b)) (people (duo v w)) := by
    apply unlike (u:=v) (v:=z)
    · simp [duo,Faces.plus,dot,f,g,q,r]
    simp [duo,Faces.plus,dot,h,j,k]
  exact y x t p

end Xinghan.Marked.Listen.Hear.Floor
