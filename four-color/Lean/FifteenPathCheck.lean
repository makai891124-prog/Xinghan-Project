import FifteenPathFree

/-!
第一次发现矛盾的分支，必须容得下此前全对而现在听错的所有词，也须容得下本次排除的该组旧候选。这就是每次复核容量里减一的理由。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Local
open Q
variable {n : Nat}

variable {s : Blocks n} {c : Spent n} {i j : Nat} {q : Link}

theorem stale {w : Word n} (f : ¬Fresh c q) (u : c w=0) : ask w q=false := by
  cases e : ask w q
  · rfl
  exact False.elim (f ⟨w,u,e⟩)

theorem check_clean (f : ¬Fresh c q) :
    clean (step c q false)=clean c := by
  funext w
  by_cases a : c w=0
  · simp [clean,step,stale f a]
  simp [clean,step,a]

theorem check_fixed (f : ¬Fresh c q) (s : Blocks n) (j : Nat) :
    fixed s (step c q false) j=fixed s c j := by
  funext w
  by_cases a : c w=0
  · simp [fixed,step,stale f a]
  simp [fixed,step,a]

theorem check_else (h : Hist s c) (g : confined s i q) (f : ¬Fresh c q) (u : i≠j) :
    spent s (step c q false) j=spent s c j := by
  funext w
  rw [spent_step g h]
  by_cases a : c (mute s j w)=0
  · have k := stale f a
    rw [muted g,ite_eq_right u] at k
    simp [take,k]
  simp [take,spent,u,a]

/-- In the inconsistent child one sees all the clean words plus at least
    the old candidates discarded by this test in the tested group. -/
theorem check_other (f : ¬Fresh c q) (t : Nat) (s : Blocks n) (i : Nat) (w : Word n) :
    clean c w + spent s c i w ≤
      left t (step c q true w) + spent s (step c q false) i w := by
  by_cases a : c w=0
  · simp [clean,spent,step,stale f a,left,a]
  by_cases b : c w=1 ∧ c (mute s i w)=0
  · have k := stale f b.2
    cases z : ask w q <;> simp [spent,clean,step,k,z,b.1,b.2,left]
  simp [spent,clean,a,b]

theorem check_mass {t} (f : ¬Fresh c q) (s : Blocks n) (i : Nat)
    (other : Solves t (step c q true)) :
    amount n (clean c)+amount n (spent s c i) ≤
      2^t+amount n (spent s (step c q false) i) := by
  have a := mono (check_other f t s i)
  rw [sum_add,sum_add] at a
  exact Nat.le_trans a (Nat.add_le_add_right (weight_limit other) _)

end Xinghan.Marked.Contact.Span.Echo.Local
