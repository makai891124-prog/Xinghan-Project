import FifteenPivotImage

/-!
任何一点和两点的成功组合都要求行可独立指定。额外删去两点列只会缩小可达集合。
-/
namespace Xinghan.Marked.Pivot

open Q

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}

omit [DecidableEq S] in
theorem no_rows (S : Type) : Onto ([] : List (List S)) := by
  intro w h
  obtain rfl : w = [] := List.length_eq_zero_iff.mp h
  exact ⟨fun _ => false,rfl⟩

omit [DecidableEq S] in
theorem spent (u : used [] ls) (o : Onto ls) : ls = [] := by
  cases ls with
  | nil => rfl
  | cons a gs =>
    have e : a = [] := by
      cases a with
      | nil => rfl
      | cons l t => exact False.elim (List.not_mem_nil (u _ List.mem_cons_self _ List.mem_cons_self))
    obtain ⟨c,g⟩ := o (true::List.replicate gs.length false) (by simp)
    simp [signal,e,bit] at g

theorem required (s : List S) (d : S → Nat) (n : s.Nodup) (u : used s ls) (c : Clean ls) (k : binary d s ls ≠ 0) :
    Onto ls := by
  induction s generalizing ls with
  | nil =>
    cases ls with
    | nil => exact no_rows _
    | cons => exact False.elim (k rfl)
  | cons x s ih =>
    obtain ⟨f,m⟩ := List.nodup_cons.mp n
    rw [binary] at k
    split at k
    · have b := ih m (shed_used c u) (shed_clean x c) k
      intro w z
      obtain ⟨a,m⟩ := b w (by rw [shed_keeps]; exact z)
      exact ⟨setBit x false a,by rw [shed_signal c,m]⟩
    apply onto_perm (regroup x ls).symm
    cases e : (isolate x ls).1 with
    | nil => rw [e] at k; exact False.elim (k rfl)
    | cons l gs =>
      rw [e] at k
      obtain ⟨a,b⟩ := split_used c u
      rw [e] at a
      exact expand_onto f a b (ih m (use_parts (mix_used a) b)
        (clean_parts (mix_clean _ _) (split_clean c x).2) k)

theorem binary_congr {a b : S → Nat} (s : List S) (ls : List (List S))
    (h : ∀ i ∈ s, a i = b i) : binary a s ls = binary b s ls := by
  induction s generalizing ls with
  | nil => rfl
  | cons x s ih =>
    have v := h x List.mem_cons_self
    have z : ∀ i ∈ s, a i = b i := fun i m => h _ (List.mem_cons_of_mem _ m)
    rw [binary,binary,v]
    split
    · exact ih _ z
    cases (isolate x ls).1 with
    | nil => rfl
    | cons => exact ih _ z

theorem no_hits (k : (isolate x ls).1 = []) :
    shed x ls = ls ∧ (isolate x ls).2 = ls := by
  induction ls with
  | nil => exact ⟨rfl,rfl⟩
  | cons a ls ih =>
    by_cases m : x ∈ a
    · simp [isolate,m] at k
    simp only [isolate,m,↓reduceIte] at k
    obtain ⟨v,w⟩ := ih k
    rw [isolate,ite_eq_right m]
    change (a.erase x)::shed x ls = _ ∧ a::(isolate x ls).2 = _
    rw [List.erase_of_not_mem m,v,w]
    exact ⟨rfl,rfl⟩

end Xinghan.Marked.Pivot
