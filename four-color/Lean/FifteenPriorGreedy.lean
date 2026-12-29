import FifteenPriorDimension

/-!
按原顺序考察问题。若前面选中的边全灭时这题必灭，就跳过它。对每种六面标号和每个时刻，简化后的路若还全灭，原路此刻也还全灭。
-/
namespace Xinghan.Marked.Listen.Hear.Prior

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task Mean

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}
variable {L R T : List Border}

theorem prior_to (a : Silent F (l.take (n+1))) : Silent F (l.take n) := by
  intro i m
  by_cases h : n<l.length
  · rw [List.take_succ_eq_append_getElem h] at a
    exact a i (List.mem_append_left _ m)
  rw [List.take_of_length_le (Nat.le_of_not_gt h)] at m
  rw [List.take_of_length_le (by omega : l.length≤n+1)] at a
  exact a i m

theorem on_more : Silent F (e::l) ↔ e.read F=false ∧ Silent F l := by
  simp [Silent]

theorem prune (L : List Border) (u : Full T) :
    ∃ l : List Border,l.Sublist L ∧ Full (l.reverse++T) ∧
      ∀ (F : Paint) (n : Nat),Silent F T → Silent F (l.take n) → Silent F (L.take n) := by
  induction L generalizing T with
  | nil => exact ⟨[],.slnil,u,fun F n _ t => t⟩
  | cons e L ih =>
    by_cases k : ∃ G : Paint,Silent G T ∧ e.read G=true
    · obtain ⟨G,m,v⟩ := k
      obtain ⟨l,i,j,a⟩ := ih (new_bit u m v)
      refine ⟨e::l,.cons_cons _ i,by simpa using j,?_⟩
      intro F n y z
      cases n with
      | zero => simp [Silent]
      | succ n =>
        rw [List.take_succ_cons,on_more] at z ⊢
        exact ⟨z.1,a _ n (on_more.mpr ⟨z.1,y⟩) z.2⟩
    obtain ⟨l,i,j,a⟩ := ih u
    refine ⟨l,.cons _ i,j,?_⟩
    intro F n y z
    cases n with
    | zero => simp [Silent]
    | succ n =>
      rw [List.take_succ_cons,on_more]
      exact ⟨Bool.eq_false_iff.mpr (fun f => k ⟨F,y,f⟩),a _ n y (prior_to z)⟩

theorem compact (L : List Border) :
    ∃ l : List Border,l.Sublist L ∧ Full l.reverse ∧
      ∀ (F : Paint) (n : Nat),Silent F (l.take n) → Silent F (L.take n) := by
  obtain ⟨l,i,j,k⟩ := prune L full_empty
  exact ⟨l,i,by simpa using j,fun F n => k F n (by simp [Silent])⟩

theorem no_later (L : List Border) :
    ∃ l : List Border,l.Sublist L ∧ Full l.reverse ∧
      (∀ (F : Paint),Silent F l → Silent F L) ∧
      ∀ (F : Paint) (n : Nat),Silent F (l.take n) → Silent F (L.take n) := by
  obtain ⟨l,i,t,u⟩ := compact L
  refine ⟨l,i,t,?_,u⟩
  intro F h
  have y := u F L.length (by rwa [List.take_of_length_le i.length_le])
  rwa [List.take_length] at y

end Xinghan.Marked.Listen.Hear.Prior
