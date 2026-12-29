import FifteenBudget

/-!
先比较费用，再用非零主元消去一列。这里与图无关，行和列可以带任意名字。
用有限列表遍历。算法对相同费用采取先遇到者优先，不在证明里要求主元唯一。
-/
namespace Xinghan.Marked.Branch

open Q

/-- The tag and cost are carried unchanged while eliminating columns. -/
structure Entry (D C : Type) where
  tag : D
  cost : Nat
  row : C → Q

variable {D C : Type} {e p : Entry D C} {x : C} {rows : List (Entry D C)}

def pivot (x : C) : List (Entry D C) → Option (Entry D C)
  | [] => none
  | e :: rows =>
    if e.row x = 0 then pivot x rows
    else match pivot x rows with
         | none => some e
         | some p => if e.cost ≤ p.cost then some e else some p

def First (x : C) (rows : List (Entry D C)) (p : Entry D C) :=
  p ∈ rows ∧ p.row x ≠ 0 ∧ ∀ e ∈ rows, e.row x ≠ 0 → p.cost ≤ e.cost

theorem pivot_spec (x : C) (rows : List (Entry D C)) :
    match pivot x rows with
    | none => ∀ e ∈ rows, e.row x = 0
    | some p => First x rows p := by
  induction rows with
  | nil => simp [pivot]
  | cons e rows ih =>
    rw [pivot]
    cases h : pivot x rows <;> rw [h] at ih
    case none =>
      change ∀ a ∈ rows, a.row x = 0 at ih
      by_cases hx : e.row x = 0
      · rw [ite_eq_left hx]
        intro a ha
        rcases List.mem_cons.mp ha with rfl | m
        · exact hx
        exact ih _ m
      · rw [ite_eq_right hx]
        refine ⟨List.mem_cons_self,hx,?_⟩
        intro a ha hn
        rcases List.mem_cons.mp ha with rfl | m
        · exact Nat.le_refl _
        exact (hn (ih _ m)).elim
    case some p =>
      change First x rows p at ih
      obtain ⟨pm,pn,minimal⟩ := ih
      have lift : (e.row x ≠ 0 → p.cost ≤ e.cost) → First x (e::rows) p := by
        intro t
        refine ⟨List.mem_cons_of_mem _ pm,pn,?_⟩
        intro a ha hn
        rcases List.mem_cons.mp ha with rfl | m
        · exact t hn
        exact minimal _ m hn
      by_cases hx : e.row x = 0
      · rw [ite_eq_left hx]; exact lift fun hn => (hn hx).elim
      · rw [ite_eq_right hx]
        dsimp only
        by_cases small : e.cost ≤ p.cost
        · rw [ite_eq_left small]
          refine ⟨List.mem_cons_self,hx,?_⟩
          intro a ha hn
          rcases List.mem_cons.mp ha with rfl | m
          · exact Nat.le_refl _
          exact Nat.le_trans small (minimal _ m hn)
        · rw [ite_eq_right small]; exact lift fun _ => Nat.le_of_not_ge small

theorem pivot_none (h : pivot x rows = none) : ∀ e ∈ rows, e.row x = 0 := by
  have v := pivot_spec x rows
  rw [h] at v
  exact v

theorem pivot_ready (h : pivot x rows = some p) : First x rows p := by
  have v := pivot_spec x rows
  rw [h] at v
  exact v

end Xinghan.Marked.Branch
