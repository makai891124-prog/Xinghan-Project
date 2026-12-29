import FifteenFloorFaces

/-!
两道题最多碰四个面。若两条边相接，至多碰三个。这里对端点直接计数，不查选边表。
-/
namespace Xinghan.Marked.Listen.Hear.Floor

open Q DASFoundations Tree Fee Faces

variable {g h d b c : Event} {x y z : State} {s : Physical} {p q : Probe}
variable {n m : Nat} {v w : Face} {F G : Paint} {e : Border} {l : List Border}
variable {a b' c' t : Border} {i j : P}

def touch (a : Border) (v : Face) := v=a.left ∨ v=a.right
def shared (a t : Border) := ∃ v,touch a v ∧ touch t v
def free (l : List Border) (v : Face) := ∀ e∈l,¬touch e v

theorem crowded (u : List Face) (h : ∀ v : Face, v∈u) : 6≤u.length := by
  let list : List Face :=
    [(.z,false),(.z,true),(.a,false),(.a,true),(.b,false),(.b,true)]
  exact List.Nodup.length_le_of_subset (l₁:=list) (by decide) (fun i _ => h i)

theorem spare (u : List Face) (h : u.length<6) : ∃ v : Face,v∉u := by
  apply Classical.byContradiction
  intro k
  have f := crowded u (fun v => Classical.byContradiction fun a => k ⟨v,a⟩)
  omega

theorem fourth (u v w t : Face) : ∃ z : Face,z≠u ∧ z≠v ∧ z≠w ∧ z≠t := by
  obtain ⟨z,j⟩ := spare [u,v,w,t] (by simp)
  exact ⟨z,by simpa using j⟩

theorem sides_ne (a : Border) : a.left≠a.right := fun h => arms a (congrArg Prod.fst h)

theorem sym_meet (a : shared e t) : shared t e := by
  obtain ⟨v,u,w⟩ := a
  exact ⟨v,w,u⟩

theorem save_one (h : shared e t) :
    ∃ u,∀ v,touch e v → v=u ∨ touch t v := by
  obtain ⟨v,i,j⟩ := h
  rcases i with rfl|rfl
  · exact ⟨e.right,fun _ u => u.elim (fun f => .inr (f.symm ▸ j)) Or.inl⟩
  exact ⟨e.left,fun _ u => u.elim Or.inl (fun f => .inr (f.symm ▸ j))⟩

theorem first_free (e t : Border) :
    ∃ v w,v≠w ∧ free [e,t] v ∧ free [e,t] w := by
  obtain ⟨v,y⟩ := spare [e.left,e.right,t.left,t.right] (by simp)
  obtain ⟨w,k⟩ := spare [v,e.left,e.right,t.left,t.right] (by simp)
  refine ⟨v,w,?_⟩
  simp [free,touch] at *
  grind

theorem if_shared (y : shared e t) (v w : Face) :
    ∃ u,free [e,t] u ∧ u≠v ∧ u≠w := by
  obtain ⟨z,f⟩ := save_one y
  obtain ⟨u,g⟩ := spare [z,t.left,t.right,v,w] (by simp)
  simp at g
  refine ⟨u,?_,g.2.2.2⟩
  have a : ¬touch t u := by unfold touch; grind
  have b : ¬touch e u := fun h => (f u h).elim g.1 a
  simpa [free] using And.intro b a

end Xinghan.Marked.Listen.Hear.Floor
