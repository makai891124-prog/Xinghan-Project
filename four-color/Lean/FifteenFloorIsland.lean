import FifteenFloorGap

/-!
两道单点题无论是否重复，只要回答都灭，余下的第 2 组都含一组三人和不相交的一对，五人各在自己的组内廉价同答。
-/
namespace Xinghan.Marked.Listen.Hear.Floor

open Q DASFoundations Tree Fee Faces

variable {g h d b c : Event} {x y z : State} {s : Physical} {p q : Probe}
variable {n m : Nat} {v w : Face} {F G : Paint} {e : Border} {l : List Border}
variable {a b' c' t : Border} {i j : P}

def isolated (l : List Border) (a : Border) := ∀ e∈l,e=a ∨ ¬shared e a

theorem fixed_island (k : isolated l a) : Silent (duo a.left a.right) l := by
  intro e f
  have i := sides_ne a
  rcases k e f with rfl|u
  · simp [duo,Faces.plus,dot,Border.read,i,i.symm]
  have v : ¬touch e a.left := fun t => u ⟨_,t,.inl rfl⟩
  have w : ¬touch e a.right := fun t => u ⟨_,t,.inr rfl⟩
  rw [duo,sum_edge,off_dot v,off_dot w]
  rfl

theorem island_dot (k : isolated l a) (t : free l v) :
    Tied (remain l) := by
  apply form (fixed_island k) (still_dot t) _ _ (spread (arms a) v)
  · rw [duo_cards (arms a)]; exact Int.le_refl _
  rw [dot_cards]; exact Int.le_refl _

theorem islands (k : isolated l a) (f : isolated l t) (h : ¬shared a t) :
    Tied (remain l) := by
  apply form (fixed_island k) (fixed_island f)
  · rw [duo_cards (arms a)]; exact Int.le_refl _
  · rw [duo_cards (arms t)]; decide
  exact twin_duo (fun g => h ⟨_,.inl rfl,.inl g⟩)
    (fun g => h ⟨_,.inl rfl,.inr g⟩) (sides_ne a) (fourth ..)

theorem double_ask (e t : Border) : Tied (remain [e,t]) := by
  obtain ⟨v,w,d,i,j⟩ := first_free e t
  by_cases u : v.1=w.1
  · by_cases y : shared e t
    · obtain ⟨a,p,q,r⟩ := if_shared y v w
      exact adjacent_free i p (third_axis d u q r)
    have a : isolated [e,t] e := by
      intro f m
      rcases List.mem_cons.mp m with rfl|m
      · exact .inl rfl
      rw [List.mem_singleton.mp m]
      exact .inr (fun s => y (sym_meet s))
    exact island_dot a i
  exact adjacent_free i j u

end Xinghan.Marked.Listen.Hear.Floor
