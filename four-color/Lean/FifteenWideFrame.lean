import FifteenWideSquare

/-!
把相关行中含当前空盘的行写成 x+r，暂时保留原行内次序。
-/
namespace Xinghan.Marked.Wide

open Q Pivot

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}
variable {a b h : List (List S)}

omit [DecidableEq S] in
theorem rest_used (u : used s (k::a)) : used s a :=
  fun _ m => u _ (List.mem_cons_of_mem _ m)

omit [DecidableEq S] in
theorem here_used (u : used s (k::a)) : ∀ i ∈ k, i ∈ s := u _ List.mem_cons_self

omit [DecidableEq S] in
theorem rest_clean (c : Clean (k::a)) : Clean a :=
  fun _ m => c _ (List.mem_cons_of_mem _ m)

omit [DecidableEq S] in
theorem clean_cons (v : k.Nodup) (c : Clean a) : Clean (k::a) := by
  intro r m
  rcases List.mem_cons.mp m with rfl|m
  · exact v
  exact c _ m

omit [DecidableEq S] in
theorem lift_used (x : S) (m : ∀ i ∈ k, i ∈ s) :
    ∀ i ∈ x::k, i ∈ x::s := by
  intro i j
  rcases List.mem_cons.mp j with e|e
  · rw [e]; exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (m i e)

omit [DecidableEq S] in
theorem lift_clean (f : x ∉ s) (m : ∀ i ∈ k, i ∈ s) (c : k.Nodup) :
    (x::k).Nodup := List.nodup_cons.mpr ⟨fun h => f (m _ h),c⟩

omit [DecidableEq S] in
theorem ring_clean (f : x ∉ s) (u : used s a) (c : Clean a) (r : Clean h) :
    Clean (surround x a h) := by
  refine clean_parts ?_ r
  intro l m
  obtain ⟨v,j,rfl⟩ := List.mem_map.mp m
  exact lift_clean f (u _ j) (c _ j)

theorem shed_ring (x : S) (a h : List (List S)) :
    shed x (surround x a h) = a ++ shed x h := by
  simp [shed,surround,List.map_map,Function.comp_def]

theorem shed_fresh (f : x ∉ s) (u : used s a) (h : List (List S)) :
    shed x (a++h) = a ++ shed x h := by
  have k : a.map (fun q => q.erase x) = a.map id :=
    List.map_congr_left fun q j => List.erase_of_not_mem (fun i => f (u _ j _ i))
  rw [shed,List.map_append,k,List.map_id]
  rfl

def joined (x : S) (l : List S) (a : List (List S)) :=
  (a.map (fun r => x::r)).flatten ++ (x::l)

omit [DecidableEq S] in
theorem joined_next (x : S) (l k : List S) (a : List (List S)) :
    joined x l (k::a) = (x::k) ++ joined x l a := by
  simp [joined]


omit [DecidableEq S] in
theorem ring_used (u : used s a) (v : used (x::s) h) : used (x::s) (surround x a h) := by
  refine use_parts ?_ v
  intro l m
  obtain ⟨r,j,rfl⟩ := List.mem_map.mp m
  exact lift_used x (u _ j)

end Xinghan.Marked.Wide
