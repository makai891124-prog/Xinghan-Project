import FifteenPivotOnto

/-!
行相加按位异或。把一个开关挪到行首、删掉偶数次出现的开关、固定一个开关为零。
-/
namespace Xinghan.Marked.Pivot

open Q

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}

omit [DecidableEq S] in
theorem bit_append (l k : List S) (c : S → Bool) :
    bit (l++k) c = (bit l c ^^ bit k c) := by
  induction l with
  | nil => simp [bit]
  | cons i l ih => rw [List.cons_append,bit,bit,ih,Bool.xor_assoc]

theorem bit_erase (l : List S) (i : x ∈ l) (c : S → Bool) :
    bit (l.erase x) c = (c x ^^ bit l c) := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases e : a = x
    · subst a
      simp [bit]
    rw [List.erase_cons_tail (by simpa using e),bit,bit,
      ih ((List.mem_cons.mp i).resolve_left (Ne.symm e)),
      ← Bool.xor_assoc,Bool.xor_comm (c a),Bool.xor_assoc]

theorem bit_cancel (l : List S) (c : S → Bool) : bit (cancelSeeds l) c = bit l c := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change bit (toggleSeed a (cancelSeeds l)) c = _
    rw [bit]
    unfold toggleSeed
    split
    next h => rw [bit_erase _ h,ih]
    rw [bit,ih]

theorem regroup (x : S) (ls : List (List S)) :
    (ls.map bit).Perm ((surround x (isolate x ls).1 (isolate x ls).2).map bit) := by
  induction ls with
  | nil => exact List.Perm.refl _
  | cons a ls ih =>
    rw [List.map_cons,isolate]
    split
    next h =>
      have k : bit a = bit (x::a.erase x) := by
        funext c
        rw [bit,bit_erase _ h]
        simp
      rw [k]
      exact ih.cons _
    have e := (List.Perm.symm (List.perm_middle (a := a)
      (l₁ := (isolate x ls).1.map (fun k => x::k)) (l₂ := (isolate x ls).2))).map bit
    rw [List.map_cons] at e
    exact (ih.cons _).trans e

def setBit (x : S) (b : Bool) (c : S → Bool) := fun i => if i = x then b else c i

theorem outside (m : x ∉ l) (v : Bool) (c : S → Bool) :
    bit l (setBit x v c) = bit l c := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.mem_cons,not_or] at m
    rw [bit,bit,ih m.2]
    simp [setBit,Ne.symm m.1]

theorem outside_all (f : x ∉ s) (u : used s ls) (v : Bool) (c : S → Bool) :
    signal ls (setBit x v c) = signal ls c := by
  apply List.map_inj_left.mpr
  intro l i
  exact outside (fun j => f (u _ i _ j)) v c

theorem shed_signal (n : Clean ls) (x : S) (c : S → Bool) :
    signal ls (setBit x false c) = signal (shed x ls) c := by
  simp only [signal,shed,List.map_map,Function.comp_def]
  apply List.map_inj_left.mpr
  intro l m
  by_cases j : x ∈ l
  · rw [← outside (n _ m).not_mem_erase (x := x) false c,bit_erase _ j]
    simp [setBit]
  rw [List.erase_of_not_mem j,outside j]

end Xinghan.Marked.Pivot
