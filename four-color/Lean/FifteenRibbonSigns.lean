import FifteenRibbonStep

/-!
以中心为指数零。每个其余位置只有两种选择，同组相邻处必须交替。存在实现当且仅当所有闭路都要走偶数步。
-/
namespace Xinghan.Marked.Ribbon

open Q Needle Compass

variable {E : Type} {fs : List (Star E)} {M L T s : List E}
variable {x y z u v : E} {b c d : E → P}

def Realizes (fs : List (Star E)) (M : List E) (b : E → P) := Proper fs b ∧ blank M b

theorem other {i j : P} (e : distinct i j .z) : i≠.z ∧ j= -i := by
  unfold distinct at e
  cases i <;> cases j <;> simp_all <;> rfl

theorem alternate (g : Realizes fs M b) (t : Next fs M x y) : b x ≠ .z ∧ b y= -b x := by
  obtain ⟨z,m,e,_⟩ := at_next g.1 t
  rw [g.2 z m] at e
  exact other e

theorem untraced (g : Realizes fs M b) (t : Next fs M x y) :
    b x ≠ b y ∧ b x ≠ .z ∧ b y ≠ .z := by
  obtain ⟨z,m,e,_⟩ := at_next g.1 t
  rw [g.2 z m] at e
  exact ⟨e.1,Ne.symm e.2.2,e.2.1⟩

variable [DecidableEq E]

theorem away (m : Matching fs M) (g : Realizes fs M b) (a : Active fs M x) :
    b x≠.z := by
  obtain ⟨_,h⟩ := neighbor m a
  exact (alternate g h).1

theorem valid_turn (t : Next fs M x y) : turnBit x y=true :=
  decide_eq_true (next_off t).2.2

theorem necessary (g : Realizes fs M b) : Even fs M := by
  apply consistent (f:=fun x => decide (b x=P.a))
  intro x y h
  rw [valid_turn h]
  have a := untraced g h
  cases e : b x <;> cases f : b y <;> simp [e,f] at a ⊢

theorem proper_of (m : Matching fs M) (a : blank M b)
    (t : ∀ x y, Next fs M x y → b x≠b y ∧ b x ≠ .z ∧ b y ≠ .z) : Proper fs b := by
  have f (i j k : E) (u : center M i j k) (v : round fs i j k) :
      distinct (b i) (b j) (b k) := by
    rw [a _ u.2.2.2]
    obtain ⟨h,y,z⟩ := t _ _ ⟨k,u,.inl v⟩
    exact ⟨h,z,Ne.symm y⟩
  rintro ⟨x,y,z⟩ e
  apply (sum_zero_iff ..).mpr
  rcases m.2 _ e with h|h|h
  · exact f _ _ _ h (.inl e)
  · exact turn (turn (f y z x h (.inr (.inl e))))
  exact turn (f z x y h (.inr (.inr e)))

def assignment (M : List E) (f : E → Bool) (e : E) : P :=
  if e ∈ M then .z else if f e then .a else .b

theorem realizable (m : Matching fs M) : (∃ b, Realizes fs M b) ↔ Even fs M := by
  refine ⟨fun ⟨_,g⟩ => necessary g,fun a => ?_⟩
  obtain ⟨f,h⟩ := (feasible (way fs M) alt).mpr a
  have z : blank M (assignment M f) := by intro e v; simp [assignment,v]
  refine ⟨assignment M f,proper_of m z ?_,z⟩
  intro x y t
  obtain ⟨i,j,_⟩ := next_off t
  have r := h x y t
  rw [valid_turn t] at r
  cases u : f x <;> cases v : f y <;> simp [assignment,i,j,u,v] at r ⊢

end Xinghan.Marked.Ribbon
