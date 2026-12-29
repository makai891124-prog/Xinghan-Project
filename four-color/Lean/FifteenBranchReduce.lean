import FifteenBranchPivot

/-!
列的标号可以是全体边赋值。只要所有行都只看同一组边，就只列出那组边上的代表。
消去后等价的两列仍然等价。返回的全是原有的标签，不把线性组合当作可用方案。
-/
namespace Xinghan.Marked.Branch

open Q

variable {D C : Type} {e p : Entry D C} {x : C} {rows : List (Entry D C)} {xs : List C}

def inv : Q → Q
  | .dark => 0
  | .exp i => exp (-i)

theorem inverse {a : Q} (h : a ≠ 0) : inv a * a = 1 := by
  cases a with
  | dark => exact (h rfl).elim
  | exp i => rw [inv,← exp_add,np]; rfl

def reduce (x : C) (p e : Entry D C) : Entry D C :=
  ⟨e.tag, e.cost, fun y => e.row y + (e.row x * inv (p.row x)) * p.row y⟩

theorem clears (h : p.row x ≠ 0) (e : Entry D C) :
    (reduce x p e).row x = 0 := by
  simp only [reduce,massoc,inverse h,mul1,doubleQ]

/-- A zero column or an exact copy of a listed column needs no new index. -/
def CoversRows (xs : List C) (rows : List (Entry D C)) :=
  ∀ y, (∀ e ∈ rows, e.row y = 0) ∨ ∃ z ∈ xs, ∀ e ∈ rows, e.row y = e.row z

theorem skip (d : CoversRows (x::xs) rows) (h : pivot x rows = none) :
    CoversRows xs rows := by
  intro y
  rcases d y with r|⟨z,m,t⟩
  · exact .inl r
  rcases List.mem_cons.mp m with rfl|m
  · exact .inl fun e he => (t e he).trans (pivot_none h e he)
  exact .inr ⟨z,m,t⟩

theorem clear (d : CoversRows (x::xs) rows) (h : pivot x rows = some p) :
    CoversRows xs (rows.map (reduce x p)) := by
  obtain ⟨pm,pn,_⟩ := pivot_ready h
  intro y
  rcases d y with r|⟨z,m,t⟩
  · left
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    simp only [reduce,r a ha,r p pm,mul0,add0]
  have eq : ∀ a ∈ rows, (reduce x p a).row y = (reduce x p a).row z := by
    intro a ha
    simp only [reduce,t a ha,t p pm]
  rcases List.mem_cons.mp m with rfl|m
  · left
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact (eq a ha).trans (clears pn a)
  refine .inr ⟨z,m,?_⟩
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact eq a ha

def prune : List C → List (Entry D C) → List D
  | [], _ => []
  | y::ys, t => match pivot y t with
    | none => prune ys t
    | some a => a.tag :: prune ys (t.map (reduce y a))

theorem small (xs : List C) (rows : List (Entry D C)) :
    (prune xs rows).length ≤ xs.length := by
  induction xs generalizing rows with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [prune,List.length_cons]
    cases pivot x rows with
    | none => exact Nat.le_succ_of_le (ih _)
    | some p => exact Nat.succ_le_succ (ih _)

theorem origin {a : D} (h : a ∈ prune xs rows) : ∃ e ∈ rows, e.tag = a := by
  induction xs generalizing rows with
  | nil => simp [prune] at h
  | cons x xs ih =>
    rw [prune] at h
    cases hp : pivot x rows with
    | none => rw [hp] at h; exact ih h
    | some p =>
      rw [hp] at h
      rcases List.mem_cons.mp h with rfl|m
      · exact ⟨_,(pivot_ready hp).1,rfl⟩
      obtain ⟨b,hb,t⟩ := ih m
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
      exact ⟨_,ha,t⟩

end Xinghan.Marked.Branch
