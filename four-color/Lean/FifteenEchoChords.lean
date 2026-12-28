import FifteenEchoCycle

/-!
预排问数的精确上界。重复 e 次环路，再问补齐后的每条直径。若直径都没有区别，两半圈必各有至少两处区别。
-/
namespace Xinghan.Marked.Contact.Span.Echo
open Q

variable {n : Nat}

def ties (k : Nat) : Nat → List Link
  | 0 => []
  | i+1 => (i,i+k) :: ties k i

theorem ties_length (k m : Nat) : (ties k m).length=m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [ties,ih]

theorem diameters {w : Word n} {k m} (p : hits w (ties k m)=0) :
    ∀ j, j<m → wire w j=wire w (j+k) := by
  induction m with
  | zero => intro i l;omega
  | succ m ih =>
    simp [ties,hits,ask] at p
    intro j l
    by_cases a : j=m
    · rw [a]; exact p.1
    exact ih p.2 j (by omega)

/-- If none of the chords crosses the cut, it is repeated on both half-cycles. -/
theorem four_cross {w : Word n} (h : w≠zero n)
    (no : hits w (ties (half n) (half n))=0) : 4≤hits w (cycle n) := by
  let k := half n
  have d : n<k+k := by unfold k half;omega
  have t : ∀ j, j<k → wire w j=wire w (j+k) := diameters no
  have mid : wire w k=false := by
    have f := t 0 (by omega)
    simpa [wire_zero] using f.symm
  obtain ⟨j,q,b⟩ := exists_high h
  have e : ∃ i, i<k ∧ wire w i=true := by
    by_cases a : j<k
    · exact ⟨j,a,b⟩
    refine ⟨j-k,by omega,?_⟩
    rw [t _ (by omega),show j-k+k=j by omega,b]
  obtain ⟨i,l,f⟩ := e
  have u : 2≤hits w (run 0 k) := run_cost (Nat.zero_le i) (by omega) (wire_zero _) f
    (by simpa only [Nat.zero_add])
  have v : 2≤hits w (run k k) := run_cost (j:=i+k) (by omega) (by omega) mid
    (by rw [← t i l];exact f) (over _ d)
  rw [padded]
  exact Nat.add_le_add u v

def copies (s : List Link) : Nat → List Link
  | 0 => []
  | i+1 => s ++ copies s i

theorem copies_len (s : List Link) (e : Nat) : (copies s e).length=s.length*e := by
  induction e with
  | zero => simp [copies]
  | succ e ih => rw [copies,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem many (w : Word n) (s : List Link) (e : Nat) :
    hits w (copies s e) = hits w s*e := by
  induction e with
  | zero => simp [copies,hits]
  | succ e ih => rw [copies,hits_append,ih,Nat.mul_succ,Nat.add_comm]

def schedule (n e : Nat) := copies (cycle n) e ++ ties (half n) (half n)

theorem size (n e : Nat) : (schedule n e).length=(n+1)*e+(n+2)/2 := by
  rw [schedule,List.length_append,copies_len,ties_length,cycle,run_length];rfl

theorem fixed_upper {e : Nat} (h : 0<e) : unique_read n e (schedule n e) := by
  rw [distance_iff]
  intro w f
  rw [schedule,hits_append,many]
  by_cases p : hits w (ties (half n) (half n))=0
  · have z := Nat.mul_le_mul_right e (four_cross f p)
    omega
  have z := Nat.mul_le_mul_right e (twice f)
  omega

theorem fixed_exact {e : Nat} (u : 0<n) (v : 0<e) (t : Nat) :
    (∃ s, unique_read n e s ∧ s.length≤t) ↔ (n+1)*e+(n+2)/2 ≤ t := by
  constructor
  · rintro ⟨s,h,p⟩
    have g := fixed_lower u h
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm] at g
    omega
  intro p
  exact ⟨schedule n e,fixed_upper v,by rwa [size]⟩

end Xinghan.Marked.Contact.Span.Echo
