import FifteenFacesScreen

/-!
从任意第 2 组记忆复原面标号。参考边的三个差只需两条，第三条由前两条的异或得到。
-/
namespace Xinghan.Marked.Listen.Hear.Faces

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P} {z : Bool}
variable {p q : Probe} {g : Event} {s : Physical} {n : Nat}

variable {F G : Paint}

theorem whole_add (h : Fee.Flip i j k) (x : State) :
    (whole x i ^^ whole x j)=whole x k := by
  have b (a b c d e f g l : Bool) :
      ((a ^^ (b ^^ (c ^^ d))) ^^ (e ^^ (f ^^ (g ^^ l))))=
      ((a ^^ e) ^^ ((b ^^ f) ^^ ((c ^^ g) ^^ (d ^^ l)))) := by
    simp only [Bool.xor_left_comm,Bool.xor_comm]
  simp only [whole,mark]
  rw [b]
  simp only [two_sides h]

theorem across_add (h : Fee.Flip i j k) (F : Paint) :
    (across F i ^^ across F j)=across F k := by
  rw [base_order F h,base_order F (swap h),base_order F (forward (forward h))]
  have a (i j k : Bool) : ((j ^^ k) ^^ (i ^^ k))=(i ^^ j) := by
    cases i <;> cases j <;> cases k <;> decide
  rw [a]

theorem complete (h : Fee.Flip i j k) (d : x.total=.b)
    (f : ∀ t,side t (axis x t)=mixed F t)
    (p : whole x i=across F i) (q : whole x j=across F j) : Shows F x := by
  refine ⟨d,f,?_⟩
  intro t
  rcases Fee.three_values h.1 h.2.1 h.2.2 t with rfl|rfl|rfl
  · exact p
  · exact q
  rw [← whole_add h,← across_add h,p,q]

def base (x : State) : P → Bool
  | .z => false
  | .b => whole x .a
  | .a => whole x .b

def picture (x : State) : Paint :=
  fun a => base x a.1 ^^ (a.2 && side a.1 (axis x a.1))

theorem displays (t : x.total=.b) : Shows (picture x) x := by
  apply complete (i:=.b) (j:=.a) (k:=.z) (by unfold Fee.Flip;decide) t
  · intro i
    simp [mixed,picture]
  · simp [across,picture,turn,base]
  · simp [across,picture,turn,base]

theorem same_mixed (h : Shows F x) (l : Shows G x) (i : P) : mixed F i=mixed G i :=
  (h.2.1 i).symm.trans (l.2.1 i)

theorem fixed_diff (h : Shows F x) (l : Shows G x) (i j : P) :
    (F (i,false) ^^ G (i,false))=(F (j,false) ^^ G (j,false)) := by
  by_cases e : i=j
  · rw [e]
  obtain ⟨k,u⟩ := Fee.left_over e
  have a := (h.2.2 k).symm.trans (l.2.2 k)
  rw [base_order F (forward (forward u)),base_order G (forward (forward u))] at a
  have f (a b c d : Bool) (e : (a ^^ b)=(c ^^ d)) : (a ^^ c)=(b ^^ d) := by
    revert e; cases a <;> cases b <;> cases c <;> cases d <;> decide
  exact f _ _ _ _ a


theorem only_flip (h : Shows F x) (l : Shows G x) :
    ∃ b : Bool, ∀ v,G v=(F v ^^ b) := by
  refine ⟨F (.z,false) ^^ G (.z,false),?_⟩
  rintro ⟨i,s⟩
  rw [fixed_diff h l .z i]
  cases s
  · simp
  have a := same_mixed h l i
  unfold mixed at a
  have f (a b c d : Bool) (e : (a ^^ b)=(c ^^ d)) : d=(b ^^ (a ^^ c)) := by
    revert e; cases a <;> cases b <;> cases c <;> cases d <;> decide
  exact f _ _ _ _ a

theorem aux_flip (h : Shows F x) (v : Bool) : Shows (fun i => F i ^^ v) x := by
  have cancel (a b : Bool) : ((a ^^ v) ^^ (b ^^ v))=(a ^^ b) := by
    cases a <;> cases b <;> cases v <;> decide
  exact ⟨h.1,fun i => by rw [h.2.1]; simp only [mixed,cancel],
    fun i => by rw [h.2.2];simp only [across,cancel]⟩

end Xinghan.Marked.Listen.Hear.Faces
