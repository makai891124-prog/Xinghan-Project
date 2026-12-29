import FifteenFloorIsland

/-!
三条边相接成一块时至多碰四面。恰有一对相接时，另一条边独立且有一个空面。三条彼此不相接时，拿两条独立边。
-/
namespace Xinghan.Marked.Listen.Hear.Floor

open Q DASFoundations Tree Fee Faces

variable {g h d b c : Event} {x y z : State} {s : Physical} {p q : Probe}
variable {n m : Nat} {v w : Face} {F G : Paint} {e : Border} {l : List Border}
variable {a b' c' t : Border} {i j : P}
variable {r : Border}

def Triple (l : List Border) (a e r : Border) :=
  ∀ t∈l,t=a ∨ t=e ∨ t=r

def Form3 (l : List Border) := Tied (remain l) ∨ ∃ v w,free l v ∧ free l w ∧ v≠w

theorem as_wall (f : Form3 l) : Wall (remain l) := by
  rcases f with h|⟨v,w,i,j,t⟩
  · exact obstruction h
  exact holes i j t

theorem form_four (p : Triple l a e r) (u : shared e a)
    (w : shared r a) : Form3 l := by
  obtain ⟨i,f⟩ := save_one u
  obtain ⟨j,g⟩ := save_one w
  obtain ⟨v,h⟩ := spare [a.left,a.right,i,j] (by simp)
  obtain ⟨b,m⟩ := spare [v,a.left,a.right,i,j] (by simp)
  have clear (x : Face) (y : x∉[a.left,a.right,i,j]) : free l x := by
    simp at y
    have k : ¬touch a x := by unfold touch; grind
    intro t s
    rcases p t s with rfl|rfl|rfl
    · exact k
    · exact fun q => (f x q).elim y.2.2.1 k
    exact fun q => (g x q).elim y.2.2.2 k
  simp only [List.mem_cons,not_or] at m
  exact .inr ⟨v,b,clear v h,clear b (by simpa only [List.mem_cons,not_or] using m.2),fun f => m.1 f.symm⟩

theorem form_join (p : Triple l a e r) (u : shared e a) :
    Form3 l := by
  by_cases w : shared r a
  · exact form_four p u w
  by_cases k : shared r e
  · exact form_four (l:=l) (fun t s => by have := p t s; grind) (sym_meet u) k
  obtain ⟨i,f⟩ := save_one u
  obtain ⟨v,h⟩ := spare [a.left,a.right,i,r.left,r.right] (by simp)
  simp at h
  have i1 : isolated l r := by
    intro t s
    rcases p t s with rfl|rfl|rfl
    · exact .inr (fun y => w (sym_meet y))
    · exact .inr (fun y => k (sym_meet y))
    exact .inl rfl
  have i2 : free l v := by
    have no : ¬touch a v := by unfold touch; grind
    intro t s
    rcases p t s with rfl|rfl|rfl
    · exact no
    · exact fun q => (f v q).elim h.2.2.1 no
    unfold touch; grind
  exact .inl (island_dot i1 i2)

theorem form_three (a e r : Border) : Form3 [a,e,r] := by
  have p : Triple [a,e,r] a e r := by simp [Triple]
  by_cases u : shared e a
  · exact form_join p u
  by_cases w : shared r a
  · exact form_join (e:=r) (r:=e) (fun t s => by have := p t s;grind) w
  by_cases k : shared r e
  · exact form_join (a:=e) (r:=a) (fun t s => by have := p t s;grind) k
  have h : isolated [a,e,r] a := by
    intro t s
    rcases p t s with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr u
    exact .inr w
  have i : isolated [a,e,r] e := by
    intro t s
    rcases p t s with rfl|rfl|rfl
    · exact .inr (fun y => u (sym_meet y))
    · exact .inl rfl
    exact .inr k
  exact .inl (islands i h u)

theorem holes_on_four (p : Triple l a e r) (u : shared e a)
    (w : shared r a) : Wall (remain l) := as_wall (form_four p u w)

theorem one_join (p : Triple l a e r) (u : shared e a) :
    Wall (remain l) := as_wall (form_join p u)

theorem triple_ask (a e r : Border) : Wall (remain [a,e,r]) :=
  as_wall (form_three a e r)

end Xinghan.Marked.Listen.Hear.Floor
