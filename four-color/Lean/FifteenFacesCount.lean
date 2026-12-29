import FifteenFacesPlain

/-!
用原来记录所有 243 种记忆的同一套整数求和来统计一个面的模式。按任意一位分组，三批的个数相加恢复原数。
-/
namespace Xinghan.Marked.Listen.Hear.Faces

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P} {z : Bool}
variable {p q : Probe} {g : Event} {s : Physical} {n : Nat}
variable {F G : Paint}

def check3 (f : P → Bool) := f .z && f .b && f .a

theorem check3_iff (f : P → Bool) : check3 f=true ↔ ∀ i,f i=true := by
  constructor
  · intro h
    simp [check3] at h
    intro i; cases i
    · exact h.1.1
    · exact h.2
    exact h.1.2
  intro h
  simp [check3,h]

def people (F : Paint) : Event := fun x =>
  decide (x.total=.b) &&
    (check3 (fun i => decide (side i (axis x i)=mixed F i)) &&
     check3 (fun i => decide (whole x i=across F i)))

theorem lives : people F x=true ↔ Shows F x := by
  simp only [people,check3_iff,Bool.and_eq_true,decide_eq_true_eq,Shows]

def fixedBy (g : Event) (v : State → P) (i : P) : Event :=
  fun x => g x && decide (v x=i)

theorem fixed_iff {v : State → P} :
    fixedBy g v i x=true ↔ g x=true ∧ v x=i := by simp [fixedBy]

theorem split (g : Event) (v : State → P) :
    cards g=tri (fun i => cards (fixedBy g v i)) := by
  simp only [cards,tri]
  rw [← all_add,← all_add]
  apply congrArg all
  funext x
  unfold fixedBy
  cases g x <;> cases v x <;> rfl

theorem zero_count (h : ∀ x,g x=true → False) : cards g=0 := by
  have f : g=(fun _ => false) := by funext x; exact Bool.eq_false_iff.mpr (h _)
  rw [f]; rfl

theorem one_count (h : Exactly (fun x => g x=true)) : cards g=1 := by
  obtain ⟨x,w,t⟩ := h
  refine Int.le_antisymm (lonely g (fun a b f k => (t _ f).trans (t _ k).symm)) ?_
  rw [← one_full x]
  apply all_step
  intro y
  rw [Fee.unit_indicator]
  by_cases e : x=y
  · subst y; simp [w,yes]
  simp only [e,ite_false]
  cases g y <;> decide

theorem one_class {A : State → Prop} (h : Exactly A)
    (u : ∀ x,g x=true ↔ A x) : cards g=1 := by
  apply one_count
  obtain ⟨x,w,t⟩ := h
  exact ⟨x,(u _).mpr w,fun _ s => t _ ((u _).mp s)⟩

theorem side_count (i : P) (z : Bool) :
    tri (fun j => yes (decide (side i j=z)))=if z then 2 else 1 := by
  cases i <;> cases z <;> rfl

end Xinghan.Marked.Listen.Hear.Faces
