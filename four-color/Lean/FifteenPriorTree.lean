import FifteenPriorGreedy

/-!
把能连通六面的任意长问题清单压到五条。若其中最后一条在某个模式下独自发亮，可把前面的清单压成四条并保留这条。
-/
namespace Xinghan.Marked.Listen.Hear.Prior

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task Mean

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}
variable {L R T : List Border}

theorem join_all (a : ∀ F : Paint,Silent F l → Constant F) : Connected l := by
  apply Classical.byContradiction
  intro k
  obtain ⟨F,i,j⟩ := Faces.cut k
  exact j (a F i)

theorem shrink (h : Connected L) :
    ∃ l : List Border, l.Sublist L ∧ l.length=5 ∧ Connected l ∧
      ∀ (F : Paint) (n : Nat),Silent F (l.take n) → Silent F (L.take n) := by
  obtain ⟨l,i,j,q,a⟩ := no_later L
  have t : Connected l := join_all (fun _ p => constant_on h (q _ p))
  have w := dimension j
  rw [List.length_reverse] at w
  exact ⟨l,i,Nat.le_antisymm w (Faces.five t),t,a⟩

theorem short_bridge (h : Connected (L++[e])) (a : Silent F L) (k : e.read F=true) :
    ∃ l : List Border,l.length=4 ∧ Silent F l ∧ Connected (l++[e]) := by
  obtain ⟨l,i,j,q,_⟩ := no_later L
  have m : Silent F l := fun _ v => a _ (i.subset v)
  have t : Connected (l++[e]) := by
    apply join_all
    intro G d
    apply constant_on h
    intro r x
    rcases List.mem_append.mp x with u|u
    · exact q G (fun z b => d z (List.mem_append_left _ b)) r u
    exact d r (List.mem_append_right _ u)
  have b := Faces.five t
  have w := dimension (new_bit j (G:=F) (by simpa [Silent] using m) k)
  simp at b w
  exact ⟨l,by omega,m,t⟩

theorem sequence (U : List Probe) (h : ∀ p∈U,fee p=1) :
    ∃ l : List Border,U.map shape=l.map label := by
  induction U with
  | nil => exact ⟨[],rfl⟩
  | cons p U ih =>
    obtain ⟨e,t⟩ := Faces.one (h p List.mem_cons_self)
    obtain ⟨l,w⟩ := ih (fun i j => h _ (List.mem_cons_of_mem _ j))
    exact ⟨e::l,by simp [t,w]⟩

theorem real_sequence (l : List Border) :
    (Faces.along l).map shape=l.map label := by
  simp only [Faces.along,List.map_map]
  apply List.map_congr_left
  intro t _
  exact (face_question t).2

end Xinghan.Marked.Listen.Hear.Prior
