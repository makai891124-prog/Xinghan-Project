import FifteenFacesDouble

/-!
恰有一对相对面不同。只需一个比较就能判明哪些核心可用。一个面的标号与其他五面不同，会留下两份记忆。
-/
namespace Xinghan.Marked.Listen.Hear.Faces

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P} {z : Bool}
variable {p q : Probe} {g : Event} {s : Physical} {n : Nat}
variable {F G : Paint}


def Along (F : Paint) (i : P) := mixed F i=true ∧ ∀ t,t≠i → mixed F t=false

theorem prescribed (a : Shows F x) (m : mixed F i=false) : axis x i=i :=
  Trade.off ((a.2.1 i).trans m)

theorem one_arm (m : Along F i) (w : P) :
    Exactly (fun x => Shows F x ∧ x.core=w) ↔ side i w= !(across F i) := by
  let j := turn i
  let k := turn (turn i)
  have h : Fee.Flip i j k := orbit i
  have u := m.2 j h.1.symm
  have v := m.2 k h.2.1.symm
  constructor
  · rintro ⟨x,⟨f,rfl⟩,_⟩
    have e := f.2.2 i
    rw [tally h,f.2.1,m.1,prescribed f u,prescribed f v,
      Fee.trivial_test h.1,Fee.trivial_test h.2.1] at e
    rw [← e]; simp
  intro e
  obtain ⟨o,t⟩ := solve_bit (side j w) (side j j) (side j k) (across F j)
  obtain ⟨r,a,b⟩ := interpolate h.1 o
  let x := assemble (entries i j r j k) w
  have l : axis x i=r ∧ axis x j=j ∧ axis x k=k := three_writes h r j k w
  have f : Shows F x := by
    refine complete h rfl ?_ ?_ ?_
    · intro o
      rcases Fee.three_values h.1 h.2.1 h.2.2 o with p|p|p
      · rw [← p,l.1,a,m.1]
      · rw [← p,l.2.1,u]; simp [side]
      rw [← p,l.2.2,v]; simp [side]
    · rw [tally h,l.1,l.2.1,l.2.2,a,Fee.trivial_test h.1,Fee.trivial_test h.2.1]
      have w' : x.core=w := rfl
      rw [w',e]; simp
    rw [tally (swap h),l.1,l.2.1,l.2.2,b]; exact t
  exact ⟨x,⟨f,rfl⟩,fun _ y => coords_unique h y.1 f y.2
    ((prescribed y.1 v).trans l.2.2.symm)⟩

theorem lone_necessary (m : Along F i) (f : Shows F x) :
    side i x.core= !(across F i) := by
  let h := orbit i
  have u := m.2 _ h.2.1.symm
  exact (one_arm m _).mp ⟨x,⟨f,rfl⟩,fun _ y => coords_unique h y.1 f y.2
    ((prescribed y.1 u).trans (prescribed f u).symm)⟩

end Xinghan.Marked.Listen.Hear.Faces
