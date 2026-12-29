import FifteenPivotAdd

/-!
把所有涉及同一变量的行移到前面。向其他行加上第一行时，两份当前变量同时消失。
-/
namespace Xinghan.Marked.Pivot

open Q

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}

def Clean (ls : List (List S)) := ∀ a ∈ ls, a.Nodup

theorem nodup_cancel (t : List S) : (cancelSeeds t).Nodup := by
  induction t with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    change (toggleSeed a (cancelSeeds t)).Nodup
    unfold toggleSeed
    split
    · exact ih.erase _
    next k => exact List.nodup_cons.mpr ⟨k,ih⟩

theorem isolate_left (x : S) (ls : List (List S)) (m : l ∈ (isolate x ls).1) :
    ∃ p ∈ ls, x ∈ p ∧ l=p.erase x := by
  induction ls with
  | nil => contradiction
  | cons a ls ih =>
    rw [isolate] at m
    split at m
    next e =>
      rcases List.mem_cons.mp m with rfl|j
      · exact ⟨a,List.mem_cons_self,e,rfl⟩
      obtain ⟨k,u,v⟩ := ih j
      exact ⟨k,List.mem_cons_of_mem _ u,v⟩
    obtain ⟨k,u,v⟩ := ih m
    exact ⟨k,List.mem_cons_of_mem _ u,v⟩

theorem isolate_right (x : S) (ls : List (List S)) (m : l ∈ (isolate x ls).2) :
    l ∈ ls ∧ x ∉ l := by
  induction ls with
  | nil => contradiction
  | cons a ls ih =>
    rw [isolate] at m
    split at m
    · exact ⟨List.mem_cons_of_mem _ (ih m).1,(ih m).2⟩
    next e =>
      rcases List.mem_cons.mp m with rfl|j
      · exact ⟨List.mem_cons_self,e⟩
      exact ⟨List.mem_cons_of_mem _ (ih j).1,(ih j).2⟩

theorem split_used (n : Clean ls) (u : used (x::s) ls) :
    used s (isolate x ls).1 ∧ used s (isolate x ls).2 := by
  constructor
  · intro r j i k
    obtain ⟨p,a,_,rfl⟩ := isolate_left x ls j
    have e : i ≠ x := fun t => (n p a).not_mem_erase (t ▸ k)
    exact (List.mem_cons.mp (u _ a _ (List.mem_of_mem_erase k))).resolve_left e
  intro r j i k
  obtain ⟨a,b⟩ := isolate_right x ls j
  exact (List.mem_cons.mp (u _ a _ k)).resolve_left (fun t => b (t ▸ k))

theorem split_clean (n : Clean ls) (x : S) :
    Clean (isolate x ls).1 ∧ Clean (isolate x ls).2 := by
  constructor
  · intro r j
    obtain ⟨p,a,_,rfl⟩ := isolate_left x ls j
    exact (n _ a).erase _
  exact fun _ i => n _ (isolate_right _ _ i).1

theorem split_read (n : Clean ls) (u : used (x::s) ls)
    (f : x ∉ s) (d : S → Nat) :
    doubled (x::s) ls d =
    doubled (x::s) (surround x (isolate x ls).1 (isolate x ls).2) d := by
  obtain ⟨a,b⟩ := split_used n u
  simp only [doubled,read,isolate_gates _ _ n,surround_show f b a]

theorem mix_used (u : used s (l::ls)) : used s (mix l ls) := by
  intro q j i k
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp j
  rcases List.mem_append.mp (cancel_sub k) with a|a
  · exact u _ List.mem_cons_self _ a
  exact u _ (List.mem_cons_of_mem _ m) _ a

theorem mix_clean (l : List S) (ls : List (List S)) : Clean (mix l ls) := by
  intro q j
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp j
  exact nodup_cancel _

theorem mix_remove (l : List S) (x : S) (a r : List (List S)) (c : S → P) :
    gates (mix (x::l) (a.map (fun k => x::k)) ++ r) c = gates (mix l a ++ r) c := by
  induction a with
  | nil => rfl
  | cons k a ih =>
    change gates (cancelSeeds ((x::l) ++ x::k) :: (mix (x::l) (a.map (fun q => x::q)) ++ r)) c =
      gates (cancelSeeds (l++k) :: (mix l a ++ r)) c
    rw [gates,gates,ih,cancel_wire,cancel_wire,wire_join,wire_join,wire,wire,
      swapAdd,doubleQ,zero_add]

end Xinghan.Marked.Pivot
