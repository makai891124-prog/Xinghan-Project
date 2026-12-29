import FifteenFacesOne

/-!
三对面都同号时，三个参考边的读数已经决定核心。六面完全相同时没有对应的记忆，否则恰好一份。
-/
namespace Xinghan.Marked.Listen.Hear.Faces

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P} {z : Bool}
variable {p q : Probe} {g : Event} {s : Physical} {n : Nat}
variable {F G : Paint}


def Plain (F : Paint) := ∀ i,mixed F i=false

theorem uniform_axis (a : Shows F x) (m : Plain F) (i : P) :
    side i x.core=across F i := by
  have h := orbit i
  have v := a.2.2 i
  rw [tally h,prescribed a (m i),prescribed a (m (turn i)),
    prescribed a (m (turn (turn i))),Fee.trivial_test h.1,Fee.trivial_test h.2.1] at v
  simpa [side] using v

theorem fixed (m : Plain F) (u : Shows F x) (v : Shows F y) : x=y := by
  have f (i : P) := (uniform_axis u m i).trans (uniform_axis v m i).symm
  have t := orbit .z
  exact coords_unique t u v (unique_two t.1 (f _) (f _))
    ((prescribed u (m _)).trans (prescribed v (m _)).symm)

theorem zero_arms (m : Plain F) :
    Exactly (Shows F) ↔ ∃ i,across F i=true := by
  constructor
  · rintro ⟨x,t,_⟩
    exact ⟨turn x.core,(uniform_axis t m (turn x.core)).symm.trans
      (Fee.trivial_test (orbit x.core).1.symm)⟩
  rintro ⟨i,e⟩
  have h := orbit i
  obtain ⟨w,k,l⟩ := interpolate h.1 (across F (turn i))
  let x := assemble id w
  have q (j : P) : whole x j=side j w := by
    have xw : x.core=w := rfl
    rw [tally (orbit j),xw]
    simp only [x,axes,id_eq,Fee.trivial_test (orbit j).1,Fee.trivial_test (orbit j).2.1]
    simp [side]
  have a : Shows F x := complete h rfl (fun j => by simp [m j,x,axes,side])
    (by rw [q,k,e]) (by rw [q,l])
  exact ⟨x,a,fun _ y => fixed m y a⟩

theorem invisible_impossible (h : Shows F x) (u : ∀ i, F i=z) : False := by
  have m : Plain F := fun i => by simp [mixed,u]
  obtain ⟨i,t⟩ := (zero_arms m).mp ⟨x,h,fun _ v => fixed m v h⟩
  simp [across,u] at t

end Xinghan.Marked.Listen.Hear.Faces
