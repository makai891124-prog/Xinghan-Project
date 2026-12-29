import FifteenBranchCache

/-!
把缓存放在消元的每一步。返回原来的行和标签，化简出的临时行不跨到下一道门。
-/
namespace Xinghan.Marked.Branch

open Q

variable {E : Type} [DecidableEq E] {p q : List (Op E)} {x : E} {v : Star E}
  {d b : E → P} {f : Row E → Q} {ρ : Row E}
variable {s : List E} {D : Type} {rows : List (Entry D (E → P))} {c : E → P}

def compress (s : List E) : List (E → P) → List (Entry D (E → P)) → List D
  | [], _ => []
  | c :: tail, entries =>
    match pivot c entries with
    | none => compress s tail entries
    | some a => a.tag :: compress s tail (entries.map (subtract s c a))

theorem exact_compress (cols : List (E → P)) (h : ∀ e ∈ rows, Sees s e.row) :
    compress s cols rows = prune cols rows := by
  induction cols generalizing rows with
  | nil => rfl
  | cons c cols ih =>
    rw [compress,prune]
    cases hp : pivot c rows with
    | none => exact ih h
    | some a =>
      have ha := h a (pivot_ready hp).1
      have t : rows.map (subtract s c a) = rows.map (reduce c a) := by
        apply List.map_congr_left
        intro b m
        exact sub_eq ha (h b m) c
      change _ :: _ = _ :: _
      rw [t]
      apply congrArg (List.cons _)
      apply ih
      intro e n
      obtain ⟨b,m,rfl⟩ := List.mem_map.mp n
      exact local_reduction ha (h _ m) _

abbrev Card (E : Type) := Entry (E → P) (E → P)

def copyCard (e : Card E) : Entry (Card E) (E → P) := ⟨e,e.cost,e.row⟩

def trim (s : List E) (t : List (Card E)) : List (Card E) :=
  compress s (pool s) (t.map copyCard)

theorem exact_trim (p : List (Op E)) (tags : List (E → P)) :
    trim (front p) (tags.map (candidate p)) = (select p tags).map (candidate p) := by
  unfold trim select
  rw [exact_compress,← prune_name,List.map_map,List.map_map]
  · rfl
  intro e m
  obtain ⟨a,n,rfl⟩ := List.mem_map.mp m
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp n
  exact locality _ _

end Xinghan.Marked.Branch
