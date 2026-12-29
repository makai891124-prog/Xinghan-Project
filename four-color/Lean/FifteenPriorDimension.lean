import FifteenMeanBest

/-!
允许所有六面符号，包括全同号。把能任意填写回答的边列叫作独立的。若有一份在原列全灭、新题亮的符号，能再添一个独立位。任何独立边列至多五项。
-/
namespace Xinghan.Marked.Listen.Hear.Prior

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task Mean

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}
variable {L R T : List Border}

def Full (l : List Border) :=
  ∀ n : Nat,n<2^l.length → ∃ F : Paint, Faces.log F l=n

theorem full_empty : Full [] := by
  intro n h
  exact ⟨fun _ => false,by simp at h;rw [h];rfl⟩

theorem same_number (a : ∀ e∈l,e.read F=e.read G) :
    Faces.log F l=Faces.log G l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [Faces.log,a e List.mem_cons_self,ih (fun i t => a _ (List.mem_cons_of_mem _ t))]

theorem standard_number (a : Faces.log F basis=Faces.log G basis) (l : List Border) :
    Faces.log F l=Faces.log G l := by
  obtain ⟨z,h⟩ := Faces.difference Faces.spanning (Faces.aligned a)
  apply same_number
  intro r _
  rw [Border.read,Border.read,h,h]
  cases F r.left <;> cases F r.right <;> cases z <;> rfl

theorem dimension (a : Full l) : l.length≤5 := by
  have g (n : Nat) : ∃ F, n<2^l.length → Faces.log F l=n := by
    by_cases h : n<2^l.length
    · obtain ⟨F,k⟩ := a n h;exact ⟨F,fun _ => k⟩
    exact ⟨fun _ => false,fun x => (h x).elim⟩
  let phi := fun i => Classical.choose (g i)
  have decode (i : Nat) (u : i<2^l.length) : Faces.log (phi i) l=i :=
    Classical.choose_spec (g i) u
  have k : 2^l.length≤2^5 := by
    apply Recall.cardinal (fun i => Faces.log (phi i) basis) (fun i _ => Faces.length _ _)
    intro i u j v t
    exact (decode _ u).symm.trans ((standard_number t l).trans (decode _ v))
  exact Nat.le_of_not_gt (fun t => Nat.not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1<2) t) k)

theorem new_bit (u : Full l) (k : Silent G l) (v : e.read G=true) :
    Full (e::l) := by
  intro n h
  rw [List.length_cons,Nat.pow_succ] at h
  obtain ⟨F,t⟩ := u (n/2) (by omega)
  have d := Faces.expand n
  by_cases a : e.read F=bit n
  · exact ⟨F,by rw [Faces.log,t,a];omega⟩
  have b : e.read (Faces.plus F G)=bit n := by
    rw [sum_edge,v,Bool.xor_true,Bool.eq_not_of_ne a,Bool.not_not]
  have y : Faces.log (Faces.plus F G) l=Faces.log F l := by
    apply same_number
    intro i m
    rw [sum_edge,k i m,Bool.xor_false]
  exact ⟨Faces.plus F G,by rw [Faces.log,b,y,t];omega⟩

end Xinghan.Marked.Listen.Hear.Prior
