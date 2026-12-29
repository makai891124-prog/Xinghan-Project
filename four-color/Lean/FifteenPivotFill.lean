import FifteenPivotNeed

/-!
固定哪些盘留空后，在剩余矩阵中逐列找主元。用到的列放一点，没有行再使用的列放两点。
-/
namespace Xinghan.Marked.Pivot

open Q

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}

def fill : List S → List (List S) → S → Nat
  | [],_ => fun _ => 0
  | x::s,ls =>
    match (isolate x ls).1 with
    | [] => newDots x 2 (fill s (shed x ls))
    | p::a => newDots x 1 (fill s (mix p a ++ (isolate x ls).2))

def Good (s : List S) (ls : List (List S)) (d : S → Nat) :=
  degreeZero s ls d ∧ binary d s ls = 1 ∧ (∀ i ∈ s, 0 < d i ∧ d i ≤ 2) ∧
    (∀ i, i ∉ s → d i = 0)

theorem good_extend {k : Nat} (f : x ∉ s) (old : Good s gs d)
    (m : 0 < k ∧ k ≤ 2) (deg : k + ls.length = gs.length + 2)
    (val : binary (newDots x k d) (x::s) ls = binary (newDots x k d) s gs) :
    Good (x::s) ls (newDots x k d) := by
  obtain ⟨a,b,j,p⟩ := old
  have eq : ∀ i ∈ s, newDots x k d i = d i := by
    intro i v
    simp [newDots,show i ≠ x from fun z => f (z ▸ v)]
  have top : newDots x k d x = k := by simp [newDots]
  refine ⟨?_,val.trans ((binary_congr _ _ eq).trans b),?_,?_⟩
  · rw [degreeZero,timesUsed,top,uses_match _ eq,List.length_cons]
    rw [degreeZero] at a
    omega
  · intro i y
    rcases List.mem_cons.mp y with rfl|i'
    · rw [top]; exact m
    rw [eq _ i']
    exact j _ i'
  intro i y
  simp only [List.mem_cons,not_or] at y
  simp [newDots,y.1,p _ y.2]

theorem fill_correct (n : s.Nodup) (c : Clean ls) (u : used s ls) (o : Onto ls) :
    Good s ls (fill s ls) := by
  induction s generalizing ls with
  | nil =>
    obtain rfl := spent u o
    exact ⟨rfl,rfl,by simp,fun _ _ => rfl⟩
  | cons x s ih =>
    obtain ⟨f,b⟩ := List.nodup_cons.mp n
    obtain ⟨a,v⟩ := split_used c u
    have r := onto_perm (regroup x ls) o
    cases e : (isolate x ls).1 with
    | nil =>
      have t := ih b (shed_clean x c) (shed_used c u) (by rw [(no_hits e).1]; exact o)
      rw [fill,e]
      apply good_extend f t (by decide)
      · rw [shed_keeps,Nat.add_comm]
      rw [binary]
      simp only [newDots,↓reduceIte]
    | cons l gs =>
      rw [e] at a r
      have t := ih b (clean_parts (mix_clean _ _) (split_clean c x).2)
        (use_parts (mix_used a) v) (reduce_onto x l gs _ r)
      rw [fill,e]
      apply good_extend f t (by decide)
      · have z := isolate_size x ls
        rw [e,List.length_cons] at z
        rw [List.length_append,mix,List.length_map]
        omega
      rw [binary]
      simp [newDots,e]

end Xinghan.Marked.Pivot
