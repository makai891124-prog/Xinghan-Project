import FifteenPivotTwo

/-!
每张盘都已有点时，不需要限制一行中有多少字母或每个字母出现几行。
先看该列有几个点，满两点就删列，一点就选一行消元。
-/
namespace Xinghan.Marked.Pivot

open Q

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}

def binary (d : S → Nat) : List S → List (List S) → Q
  | [], ls => if ls.isEmpty then 1 else 0
  | x::s, ls =>
    if d x = 2 then binary d s (shed x ls) else
    match (isolate x ls).1 with
    | [] => 0
    | p::a => binary d s (mix p a ++ (isolate x ls).2)

omit [DecidableEq S] in
theorem one_dark (a : Q) : step .b a a a = 0 := by
  rcases a with _|(_|_|_) <;> rfl

theorem one_empty (f : x ∉ s) (c : Clean ls) (u : used (x::s) ls)
    (k : d x = 1) (b : (isolate x ls).1 = []) : doubled (x::s) ls d = 0 := by
  obtain ⟨_,v⟩ := split_used c u
  rw [split_read c u f,b]
  change doubled (x::s) (isolate x ls).2 d = _
  simp only [doubled,read,gates_off f v,cupShift,k,show cubeRoot 2 = .b from rfl,one_dark]

theorem one_left (f : x ∉ s) (n : s.Nodup) (c : Clean ls) (u : used (x::s) ls)
    (pos : ∀ i ∈ x::s, 0 < d i) (k : d x = 1) (e : degreeZero (x::s) ls d)
    (b : (isolate x ls).1 = l::gs) :
    doubled (x::s) ls d = doubled s (mix l gs ++ (isolate x ls).2) d ∧
      degreeZero s (mix l gs ++ (isolate x ls).2) d := by
  obtain ⟨w,v⟩ := split_used c u
  rw [b] at w
  have z := isolate_size x ls
  rw [b,List.length_cons] at z
  rw [degreeZero,timesUsed,k,List.length_cons] at e
  constructor
  · rw [split_read c u f,b]
    apply sweep_one f n w v pos k
    simp only [degreeZero,surround,List.length_map,List.length_append,List.length_cons,timesUsed,k]
    omega
  simp only [degreeZero,mix,List.length_map,List.length_append]
  omega

theorem binary_correct (n : s.Nodup) (c : Clean ls) (u : used s ls)
    (pos : ∀ i ∈ s, 0 < d i) (cap : ∀ i ∈ s, d i ≤ 2)
    (e : degreeZero s ls d) : doubled s ls d = binary d s ls := by
  induction s generalizing ls with
  | nil =>
    have k : ls = [] := List.length_eq_zero_iff.mp (by simpa [degreeZero,timesUsed] using e)
    subst ls
    rfl
  | cons x s ih =>
    obtain ⟨f,b⟩ := List.nodup_cons.mp n
    have p : ∀ i ∈ s, 0 < d i := fun i m => pos i (List.mem_cons_of_mem _ m)
    have q : ∀ i ∈ s, d i ≤ 2 := fun i m => cap i (List.mem_cons_of_mem _ m)
    rw [binary]
    split
    next h =>
      rw [sweep_two f b c u h e]
      exact ih b (shed_clean x c) (shed_used c u) p q (shed_degree h e)
    next h =>
      have z := pos x List.mem_cons_self
      have a := cap x List.mem_cons_self
      have k : d x = 1 := by omega
      cases g : (isolate x ls).1 with
      | nil => exact one_empty f c u k g
      | cons l gs =>
        obtain ⟨t,v⟩ := one_left f b c u pos k e g
        obtain ⟨w,j⟩ := split_used c u
        rw [g] at w
        rw [t]
        exact ih b (clean_parts (mix_clean _ _) (split_clean c x).2)
          (use_parts (mix_used w) j) p q v

end Xinghan.Marked.Pivot
