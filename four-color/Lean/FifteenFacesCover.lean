import FifteenFacesFibers

/-!
每一份非恒定的面标记都恰有可行的候选集。先固定一个参考面，可行模式就与五个不全为零的二值逐一对应。
-/
namespace Xinghan.Marked.Listen.Hear.Faces

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P} {z : Bool}
variable {p q : Probe} {g : Event} {s : Physical} {n : Nat}
variable {F G : Paint}

def Constant (F : Paint) := ∃ z : Bool,∀ i,F i=z

theorem equal_faces (a : Plain F) (u : ¬∃ i,across F i=true) : Constant F := by
  have eq (x y : Bool) (h : (x ^^ y)=false) : x=y := Fee.by_xor h
  have same (i : P) : F (i,false)=F (.z,false) := by
    by_cases f : i=.z
    · rw [f]
    obtain ⟨j,l⟩ := Fee.left_over f
    have h := Bool.eq_false_iff.mpr (show across F j≠true from fun k => u ⟨j,k⟩)
    rw [base_order F (forward (forward l))] at h
    exact eq _ _ h
  refine ⟨F (.z,false),?_⟩
  rintro ⟨i,v⟩
  rw [choose F i v,a i,same]
  simp

theorem three_modes (F : Paint) : Plain F ∨ (∃ i,Along F i) ∨
    ∃ i j k,Fee.Flip i j k ∧ mixed F i=true ∧ mixed F j=true := by
  by_cases u : ∃ i,mixed F i=true
  · obtain ⟨i,v⟩ := u
    by_cases h : ∃ j,j≠i ∧ mixed F j=true
    · obtain ⟨j,e,t⟩ := h
      obtain ⟨k,p⟩ := Fee.left_over e.symm
      exact Or.inr (.inr ⟨i,j,k,p,v,t⟩)
    exact .inr (.inl ⟨i,v,fun j e => Bool.eq_false_iff.mpr (fun t => h ⟨j,e,t⟩)⟩)
  exact .inl (fun i => Bool.eq_false_iff.mpr (fun h => u ⟨i,h⟩))

theorem detected (F : Paint) : (∃ x,Shows F x) ↔ ¬Constant F := by
  constructor
  · rintro ⟨x,h⟩ ⟨v,u⟩
    exact invisible_impossible h u
  intro h
  rcases three_modes F with u|⟨i,t⟩|⟨i,j,k,v,m,n⟩
  · have w : ∃ i,across F i=true := Classical.byContradiction (fun e => h (equal_faces u e))
    obtain ⟨x,f,_⟩ := (zero_arms u).mpr w
    exact ⟨x,f⟩
  · have w : ∃ r,side i r= !(across F i) := by
      cases across F i
      · exact ⟨turn i,Fee.trivial_test (orbit i).1⟩
      exact ⟨i,by simp [side]⟩
    obtain ⟨r,e⟩ := w
    obtain ⟨x,f,_⟩ := (one_arm t r).mpr e
    exact ⟨x,f.1⟩
  have l : ∃ t,side k t=mixed F k := by
    cases mixed F k
    · exact ⟨k,by simp [side]⟩
    exact ⟨turn k,Fee.trivial_test (orbit k).1⟩
  obtain ⟨t,e⟩ := l
  obtain ⟨x,g,_⟩ := across_two v m n .z e
  exact ⟨x,g⟩

theorem possible_counts (F : Paint) :
    let n := cards (people F)
    n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=6 := by
  dsimp only
  rcases three_modes F with u|⟨i,t⟩|⟨i,j,k,v,m,n⟩
  · by_cases h : ∃ i,across F i=true
    · exact .inr (.inl (count_none u h))
    exact .inl (count_missing u h)
  · rw [count_one t]; split <;> decide
  rw [count_two v m n]; split <;> decide

end Xinghan.Marked.Listen.Hear.Faces
