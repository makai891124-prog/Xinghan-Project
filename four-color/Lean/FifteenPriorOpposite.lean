import FifteenPriorFormula

/-!
提前交卷恰对应至少有一对相对面不同号。若三对内部各自同号，相邻图里就有一对对面孤立。由此直接读出固定的三位三进制数。
-/
namespace Xinghan.Marked.Listen.Hear.Prior

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task Mean

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}
variable {L R T : List Border}
variable {W : Weights}

theorem available (h : ¬Plain F) : GoodSide F := by
  intro v w i j m
  apply Classical.byContradiction
  intro none
  apply h
  intro r0
  by_cases t : r0=v.1
  · have k : ∀ u : Face,u.1=r0 → F u=F v := by
      intro u r
      by_cases y : u=v
      · rw [y]
      by_cases z : u=w
      · rw [z,m]
      exact (third_axis i j y z (t.symm.trans r.symm)).elim
    exact by simp [mixed,k (r0,false) rfl,k (r0,true) rfl]
  have k (b : Bool) : F (r0,b)= !(F v) := Bool.eq_not_of_ne (fun e => none ⟨_,t,e⟩)
  simp [mixed,k]

theorem agree (h : Plain F) (a : GoodSide F) (i : P) :
    ∃ j,j≠i ∧ F (j,false)=F (i,false) := by
  obtain ⟨⟨j,b⟩,k,t⟩ := a (i,false) (i,true) (by simp) rfl (by_xor (h i))
  refine ⟨j,k,?_⟩
  rw [Faces.choose F j b,h] at t
  simpa using t

theorem collides (h : Plain F) (a : GoodSide F) (t : ¬Constant F) : False := by
  have common (i j k : P) (u : Fee.Flip i j k)
      (e : F (j,false)=F (k,false)) : False := by
    obtain ⟨r,p,w⟩ := agree h a i
    have d : F (j,false)=F (i,false) := by
      rcases three_values u.1 u.2.1 u.2.2 r with g|g|g
      · exact (p g.symm).elim
      · rwa [← g] at w
      rw [← g] at w
      exact e.trans w
    apply t
    refine ⟨F (i,false),?_⟩
    rintro ⟨s,b⟩
    rw [Faces.choose F s b,h,Bool.and_false,Bool.xor_false]
    rcases three_values u.1 u.2.1 u.2.2 s with g|g|g
    · rw [g]
    · rw [← g,d]
    rw [← g,← e,d]
  have e := Faces.orbit .z
  by_cases y : F (.z,false)=F (.b,false)
  · exact common _ _ _ (forward (forward e)) y
  by_cases z : F (.b,false)=F (.a,false)
  · exact common _ _ _ e z
  exact common .b .a .z (forward e) (by rw [Bool.eq_not_of_ne (Ne.symm z),Bool.eq_not_of_ne y])

theorem ready (t : ¬Constant F) : GoodSide F ↔ ¬Plain F :=
  ⟨fun a h => collides h a t,available⟩

theorem fixed_axes (a : Shows F x) :
    Plain F ↔ x.first=.z ∧ x.second=.b ∧ x.third=.a := by
  constructor
  · intro h
    exact ⟨prescribed a (h .z),prescribed a (h .b),prescribed a (h .a)⟩
  rintro ⟨i,j,k⟩ r
  rw [← a.2.1 r]
  cases r <;> simp [axis,i,j,k,side]

end Xinghan.Marked.Listen.Hear.Prior
