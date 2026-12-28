import FifteenSix

/-!
宽度下界。30 个互异的五位字会只漏掉两项。每列全体 32 项中有 16 个一。
若保留下来的每一列都有偶数个一，漏掉的两项在所有列上都相同，矛盾。
-/

namespace Xinghan.Marked

def allWords : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·)

theorem word_count (n : Nat) : (allWords n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [allWords,List.length_append,List.length_map,List.length_map,ih,Nat.pow_succ]; omega

theorem word_mem (l : List Bool) (n : Nat) : l ∈ allWords n ↔ l.length = n := by
  induction n generalizing l with
  | zero => simp [allWords]
  | succ n ih =>
    cases l with
    | nil => simp [allWords]
    | cons b l =>
      cases b <;> simp [allWords,ih]

theorem append_missing {A : Type} [DecidableEq A] {xs ys : List A} (nd : xs.Nodup)
    (sub : xs ⊆ ys) : ∃ zs, ys.Perm (xs++zs) := by
  induction xs generalizing ys with
  | nil => exact ⟨ys,List.Perm.refl _⟩
  | cons x xs ih =>
    obtain ⟨n,t⟩ := List.nodup_cons.mp nd
    have w : xs ⊆ ys.erase x := by
      intro y m
      have e : y ≠ x := fun z => n (z ▸ m)
      exact (List.mem_erase_of_ne e).mpr (sub (List.mem_cons_of_mem _ m))
    obtain ⟨zs,e⟩ := ih t w
    exact ⟨zs,(List.perm_cons_erase (sub List.mem_cons_self)).trans (List.Perm.cons _ e)⟩

def column (i : Nat) (l : List Bool) := l[i]?.getD false

theorem word_fives : (allWords 5).Nodup ∧
    (List.range 5).all (fun i => decide ((allWords 5).countP (column i) = 16)) = true := by
  decide

theorem light_count_six {l : List (List Bool)} (n : Nat) (a : l.Nodup)
    (h : ∀ w ∈ l, w.length = n) (len : l.length = 30)
    (ev : ∀ i < n, l.countP (column i) % 2 = 0) : 6 ≤ n := by
  have sub : l ⊆ allWords n := fun w m => (word_mem w n).mpr (h w m)
  have r := a.length_le_of_subset sub
  rw [word_count,len] at r
  by_cases t : n ≤ 4
  · have k : 2^n ≤ 2^4 := Nat.pow_le_pow_right (by decide) t
    omega
  by_cases t' : n = 5
  · subst n
    obtain ⟨miss,p⟩ := append_missing a sub
    have q := p.length_eq
    rw [word_count,List.length_append,len] at q
    have m : miss.length = 2 := by omega
    have shape : ∃ u v, miss = [u,v] := by
      match miss with
      | [] | [_] => simp at m
      | x::y::xs =>
        simp only [List.length_cons] at m
        have z : xs = [] := List.length_eq_zero_iff.mp (by omega)
        exact ⟨x,y,by rw [z]⟩
    obtain ⟨u,v,rfl⟩ := shape
    have ne := (List.nodup_append.mp (p.nodup word_fives.1)).2.1
    have x := (word_mem u 5).mp (p.mem_iff.mpr (by simp))
    have y := (word_mem v 5).mp (p.mem_iff.mpr (by simp))
    have same (i : Nat) (a : i < u.length) (b : i < v.length) : u[i] = v[i] := by
      have k : i < 5 := by omega
      have e := ev i k
      have z : (allWords 5).countP (column i) = 16 :=
        of_decide_eq_true (List.all_eq_true.mp word_fives.2 i (List.mem_range.mpr k))
      rw [List.Perm.countP_eq _ p,List.countP_append] at z
      have ca : column i u = u[i] := by simp [column,List.getElem?_eq_getElem a]
      have cb : column i v = v[i] := by simp [column,List.getElem?_eq_getElem b]
      rw [List.countP_cons,List.countP_cons,ca,cb,List.countP_nil] at z
      cases f : u[i] <;> cases g : v[i] <;> simp [f,g] at z <;> first | rfl | omega
    have equal := List.ext_getElem (x.trans y.symm) same
    simp [equal] at ne
  omega

theorem thirty_minimum {T : Type} (l : List T) (f : T → Nat → Bool)
    (h : ((List.range 30).map (address l f)).Nodup)
    (e : ∀ t ∈ l, ((List.range 30).filter (f t)).length % 2 = 0) :
    6 ≤ l.length := by
  refine light_count_six _ h ?_ (by simp) ?_
  · intro w m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    simp [address]
  intro i a
  have v : column i ∘ address l f = f l[i] := by
    funext j
    simp [column,address,List.getElem?_map,List.getElem?_eq_getElem a]
  rw [List.countP_map,v,List.countP_eq_length_filter]
  exact e _ (List.getElem_mem a)

theorem six_exact : sixMaps.length = 6 ∧ ((List.range 30).map sixCode).Nodup ∧
    (∀ t ∈ sixMaps, ((List.range 30).filter (sixBit t)).length % 2 = 0) := by
  refine ⟨rfl,thirty_distinct,?_⟩
  intro t u
  have e : ((List.range 30).filter (sixBit t)).length = 14 :=
    of_decide_eq_true (List.all_eq_true.mp six_sizes t u)
  rw [e]

end Xinghan.Marked
