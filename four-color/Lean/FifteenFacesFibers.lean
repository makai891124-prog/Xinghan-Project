import FifteenFacesCount

/-!
同一个面模式背后的第 2 组记忆数。按发生改变的对面数量来求。答案可为零、一、二、三或六。
-/
namespace Xinghan.Marked.Listen.Hear.Faces

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P} {z : Bool}
variable {p q : Probe} {g : Event} {s : Physical} {n : Nat}
variable {F G : Paint}

theorem by_two (h : Fee.Flip i j k) (m : mixed F i=true) (n : mixed F j=true)
    (w v : P) :
    cards (fixedBy (fixedBy (people F) State.core w) (fun x => axis x k) v)=
      yes (decide (side k v=mixed F k)) := by
  by_cases u : side k v=mixed F k
  · rw [decide_eq_true u]
    exact one_class ((two_axes h m n w v).mpr u) fun x => by
      simp [fixed_iff,lives,Fits,and_assoc]
  rw [decide_eq_false u]
  apply zero_count
  intro x f
  simp only [fixed_iff,lives] at f
  exact u (f.2 ▸ f.1.1.2.1 k)

theorem count_two (h : Fee.Flip i j k) (m : mixed F i=true) (n : mixed F j=true) :
    cards (people F) = if mixed F k then 6 else 3 := by
  have aux (w : P) : cards (fixedBy (people F) State.core w) =
      if mixed F k then 2 else 1 := by
    rw [split _ (fun x => axis x k)]
    simp only [by_two h m n,side_count]
  rw [split _ State.core]
  simp only [aux,tri]
  cases mixed F k <;> rfl

theorem count_one (m : Along F i) :
    cards (people F) = if across F i then 1 else 2 := by
  have aux (w : P) : cards (fixedBy (people F) State.core w)=
      yes (decide (side i w= !(across F i))) := by
    by_cases u : side i w= !(across F i)
    · rw [decide_eq_true u]
      exact one_class ((one_arm m w).mpr u) fun x => by simp [fixed_iff,lives]
    rw [decide_eq_false u]
    apply zero_count
    intro x f
    simp only [fixed_iff,lives] at f
    exact u (f.2 ▸ lone_necessary m f.1)
  rw [split _ State.core]
  simp only [aux,side_count]
  cases across F i <;> rfl

theorem count_none (m : Plain F) (v : ∃ i,across F i=true) :
    cards (people F)=1 :=
  one_class ((zero_arms m).mpr v) fun _ => lives

theorem count_missing (m : Plain F) (v : ¬∃ i,across F i=true) :
    cards (people F)=0 := by
  apply zero_count
  intro x h
  have f := lives.mp h
  exact v ((zero_arms m).mp ⟨x,f,fun _ k => fixed m k f⟩)

theorem count_three (m : ∀ i, mixed F i=true) : cards (people F)=6 := by
  rw [count_two (orbit .z) (m _) (m _),m]; rfl

end Xinghan.Marked.Listen.Hear.Faces
