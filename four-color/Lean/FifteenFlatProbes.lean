import FifteenFlatReverse

/-!
只有恰好 d 次的探针时，非空乘积可以重复一条边来补齐次数。三岔口任挑两条边至少一条为厚边，由此恢复空乘积。
-/
namespace Xinghan.Marked.Flat

open Sector
variable {ι : Type}

def silent (s : Table ι) (d : Nat) := ∀ q, q.length=d → moment s q=false

def nonemptyStar (s : Table ι) (i j : ι) :=
  ∀ u ∈ s, u i=true ∨ u j=true

theorem again (s : Table ι) (i : ι) (w : List ι) (n : Nat) :
    moment s (List.replicate n i++i::w)=moment s (i::w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [← ih]
    apply same
    intro x _
    cases p : x i <;> simp [test,p]

theorem nonempty_read {s : Table ι} {d} (h : silent s d) (i : ι)
    (w : List ι) (b : (i::w).length≤d) : moment s (i::w)=false := by
  rw [← again s i w (d-(i::w).length)]
  exact h _ (by rw [List.length_append,List.length_replicate];omega)

theorem total (s : Table ι) (i j : ι) (h : nonemptyStar s i j) :
    moment s [] = (moment s [i] ^^ moment s [j] ^^ moment s [i,j]) := by
  unfold moment
  rw [← add,← add]
  apply same
  intro u p
  have r := h u p
  cases e : u i <;> cases b : u j <;> simp_all [test]

theorem through {s : Table ι} {d} (h : silent s d) (i j : ι) (g : nonemptyStar s i j)
    (b : 2≤d) : dark s d := by
  intro q a
  match q with
  | i::w => exact nonempty_read h i w a
  | [] =>
    rw [total s i j g,nonempty_read h i [] (by simp;omega),
      nonempty_read h j [] (by simp;omega),nonempty_read h i [j] b]
    rfl


theorem forced {s : Table ι} {d} (f : s.Nodup) (p : s≠[])
    (i j : ι) (g : nonemptyStar s i j) (b : 2≤d) (small : s.length<2^(d+1)) :
    ∃ q, q.length=d ∧ moment s q=true := by
  apply Classical.byContradiction
  intro no
  have h : silent s d := fun q r => Bool.eq_false_iff.mpr fun t => no ⟨q,r,t⟩
  exact Nat.not_lt.mpr (lower f (through h _ _ g b) p) small

theorem at_limit {s : Table ι} {d} (f : s.Nodup)
    (i j : ι) (g : nonemptyStar s i j) (b : 2≤d) (n : s.length=2^(d+1)) :
    silent s d ↔ affine s := by
  rw [← equality_case f n]
  exact ⟨fun h => through h _ _ g b,fun h q z => h q (Nat.le_of_eq z)⟩

theorem eight {s : Table ι} (f : s.Nodup) (p : s≠[])
    (i j : ι) (g : nonemptyStar s i j) (h : silent s 2) :
    8≤s.length ∧ (s.length=8 → affine s) := by
  have t := through h _ _ g (by decide)
  exact ⟨lower f t p,rigid f t⟩

end Xinghan.Marked.Flat
