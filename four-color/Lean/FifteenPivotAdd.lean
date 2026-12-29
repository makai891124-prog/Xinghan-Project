import FifteenPivotSquare

/-!
保留一行，向其他若干行同时加上它。这里的许可来自该行所有字母已有点。
-/
namespace Xinghan.Marked.Pivot

open Q

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}

omit [DecidableEq S] in
theorem gate_perm (p : ls.Perm gs) (c : S → P) : gates ls c = gates gs c := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [gates,gates,ih]
  | swap x y l => simp only [gates]; rw [← massoc,prodQ (wire y c),massoc]
  | trans _ _ a b => exact a.trans b

theorem row_perm (s : List S) (d : S → Nat) (p : ls.Perm gs) :
    doubled s ls d = doubled s gs d := by
  rw [doubled,doubled,funext (gate_perm p)]

omit [DecidableEq S] in
theorem row_used (u : used s (l::k::ls)) : used s (l::ls) := by
  intro a b
  rcases List.mem_cons.mp b with rfl|m
  · exact u _ List.mem_cons_self
  exact u _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))

theorem add_pivot (n : s.Nodup) (u : used s (l::k::ls))
    (pos : ∀ y ∈ l, 0 < d y) (deg : degreeZero s (l::k::ls) d) :
    doubled s (l::k::ls) d = doubled s (l::cancelSeeds (l++k)::ls) d := by
  have e : gates (l::cancelSeeds (l++k)::ls) =
      fun c => gates (l::l::ls) c + gates (l::k::ls) c := by
    funext c
    simp only [gates,cancel_wire,wire_join,spread,splash]
  have a := square_dark n (row_used u) pos (by simpa [degreeZero] using deg)
  rw [doubled,doubled,e,read_add]
  unfold doubled at a
  rw [a,zero_add]

def mix (p : List S) (a : List (List S)) := a.map fun k => cancelSeeds (p++k)

omit [DecidableEq S] in
theorem push_row (l k : List S) (a r : List (List S)) :
    (l::k::(a++r)).Perm (l::(a++k::r)) := by
  apply List.Perm.cons
  induction a with
  | nil => exact List.Perm.refl _
  | cons c a ih =>
    rw [List.cons_append,List.cons_append]
    exact (List.Perm.swap _ _ _).trans (ih.cons _)

theorem cancel_sub {i : S} (a : i ∈ cancelSeeds t) : i ∈ t := by
  induction t with
  | nil => contradiction
  | cons x t ih =>
    change i ∈ toggleSeed x (cancelSeeds t) at a
    unfold toggleSeed at a
    split at a
    · exact List.mem_cons_of_mem _ (ih (List.mem_of_mem_erase a))
    rcases List.mem_cons.mp a with rfl|b
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih b)

theorem mix_rows (n : s.Nodup) (a : List (List S)) (u : used s (l::(a++ls)))
    (pos : ∀ y ∈ l, 0 < d y) (deg : degreeZero s (l::(a++ls)) d) :
    doubled s (l::(a++ls)) d = doubled s (l::(mix l a++ls)) d := by
  induction a generalizing ls with
  | nil => rfl
  | cons b a ih =>
    rw [List.cons_append] at u deg ⊢
    let p := push_row l b a ls
    have v : used s (l::(a++b::ls)) := fun _ m => u _ (p.symm.subset m)
    have g : degreeZero s (l::(a++b::ls)) d := by
      rw [degreeZero,← p.length_eq]; exact deg
    have step := ih v g
    rw [row_perm _ _ p,step,← row_perm _ _ (push_row l b (mix l a) ls)]
    apply add_pivot n _ pos
    · simpa [degreeZero,mix] using deg
    intro q i x j
    rcases List.mem_cons.mp i with rfl|i
    · exact u _ List.mem_cons_self _ j
    rcases List.mem_cons.mp i with rfl|i
    · exact u _ (List.mem_cons_of_mem _ List.mem_cons_self) _ j
    rcases List.mem_append.mp i with k|k
    · obtain ⟨f,m,rfl⟩ := List.mem_map.mp k
      have sub : x ∈ l++f := cancel_sub j
      rcases List.mem_append.mp sub with r|r
      · exact u _ List.mem_cons_self _ r
      exact u _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ m))) _ r
    exact u _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ k))) _ j

end Xinghan.Marked.Pivot
