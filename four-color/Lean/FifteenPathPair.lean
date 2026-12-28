import FifteenPathGreedy
import FifteenPathFixed

/-!
两个任意长度的组有直接递归判据。总长度均为十一。八加三允许四份，九加二却必须再多留一问。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Local
open Q
variable {n : Nat}

def duo (a b : Nat) : Need :=
  fun i => if i=0 then a else if i=1 then b else 0

def works : Nat → Nat → Nat → Bool
  | a,b,0 => decide (a=0 ∧ b=0)
  | a,b,d+1 => if b≤a then works (a-(2^d-1)) b d else works a (b-(2^d-1)) d

theorem works_iff (a b d) : works a b d=true ↔ can (duo a b) d := by
  induction d generalizing a b with
  | zero =>
    rw [works,decide_eq_true_eq,exhausted]
    constructor
    · rintro ⟨rfl,rfl⟩ i; simp [duo]
    intro h
    exact ⟨h 0,h 1⟩
  | succ d ih =>
    rw [works]
    split
    · rename_i h
      have m (j) : duo a b j ≤ duo a b 0 := by
        simp [duo];split <;> first | omega | (split <;> omega)
      have eq : spend (duo a b) 0 d=duo (a-(2^d-1)) b := by
        funext j
        by_cases y : j=0
        · subst j;simp [spend,duo]
        simp [duo,spend,y,Ne.symm y]
      rw [greedy m,eq,ih]
    rename_i h
    have m (j) : duo a b j ≤ duo a b 1 := by
      simp [duo];split <;> first | omega | (split <;> omega)
    have eq : spend (duo a b) 1 d=duo a (b-(2^d-1)) := by
      funext j
      by_cases y : j=1
      · subst j;simp [spend,duo]
      simp [duo,spend,y,Ne.symm y]
    rw [greedy m,eq,ih]

theorem pair_test {s : Blocks n} (o : Order s) {a b} (r : size s=duo a b) (d) :
    Walk o (n+d) (fun _ => 0) ↔ works a b d=true := by
  rw [path_exact,works_iff,←r]
  rfl

theorem contrast :
    can (duo 8 3) 4 ∧ ¬can (duo 9 2) 4 ∧ can (duo 9 2) 5 := by
  simp only [←works_iff]
  decide

end Xinghan.Marked.Contact.Span.Echo.Local
