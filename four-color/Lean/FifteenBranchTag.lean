import FifteenBranchSearch

/-!
标签可以带回原始的行向量。选主元和消元只比较代价和读数，故重新包装标签不影响选择。
-/
namespace Xinghan.Marked.Branch

open Q

variable {D C B : Type} {e p : Entry D C} {x : C} {rows : List (Entry D C)} {xs : List C}

def name (g : D → B) (e : Entry D C) : Entry B C := ⟨g e.tag,e.cost,e.row⟩

theorem pivot_name (g : D → B) (x : C) (rows : List (Entry D C)) :
    pivot x (rows.map (name g)) = (pivot x rows).map (name g) := by
  induction rows with
  | nil => rfl
  | cons e rows ih =>
    rw [List.map_cons,pivot,pivot,ih]
    cases hp : pivot x rows with
    | none => by_cases h : e.row x = 0 <;> simp only [name,h,ite_true,ite_false,Option.map_none,Option.map_some]
    | some p =>
      by_cases h : e.row x = 0 <;> by_cases v : e.cost ≤ p.cost <;>
        simp only [name,h,v,ite_true,ite_false,Option.map_some]

theorem reduce_name (g : D → B) (x : C) (p : Entry D C) (rows : List (Entry D C)) :
    (rows.map (name g)).map (reduce x (name g p)) = (rows.map (reduce x p)).map (name g) := by
  rw [List.map_map,List.map_map]
  rfl

theorem prune_name (g : D → B) (xs : List C) (rows : List (Entry D C)) :
    prune xs (rows.map (name g)) = (prune xs rows).map g := by
  induction xs generalizing rows with
  | nil => rfl
  | cons x xs ih =>
    rw [prune,prune,pivot_name]
    cases pivot x rows with
    | none => exact ih _
    | some p =>
      simp only [Option.map_some,List.map_cons,reduce_name,ih]
      rfl

end Xinghan.Marked.Branch
