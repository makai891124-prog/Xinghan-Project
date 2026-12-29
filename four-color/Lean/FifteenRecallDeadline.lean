import FifteenRecallReset

/-!
对两个已给定的候选过去，允许选一段共同后续，只看是否同时复原。任意候选对都可在 n+1 步内区分或证明同效。对所有候选对而言，n 步不足。
-/
namespace Xinghan.Marked.Recall

variable {n k l r a b i j : Nat} {w v t u : List Bool}

def By (n k : Nat) (w v : List Bool) :=
  ∀ t : List Bool, t.length ≤ k → (Home n (t++w) ↔ Home n (t++v))

theorem early (h : 0<n) (e : By n k w v)
    (z : (goal n w).1+(goal n w).2 ≤ k) : goal n w=goal n v := by
  obtain ⟨a,b⟩ := bounds h w
  have m := (reset_at (w:=w) a b).mpr rfl
  exact ((reset_at a b).mp ((e _ (by simpa using z)).mp m)).symm

theorem enough (h : 0<n) (e : By n (n+1) w v) : Same n w v := by
  rw [exact h,← finish_eq h]
  by_cases t : (goal n w).1+(goal n w).2 ≤ n+1
  · exact early h e t
  by_cases u : (goal n v).1+(goal n v).2 ≤ n+1
  · exact (early h (fun _ a => (e _ a).symm) u).symm
  obtain ⟨a,b⟩ := bounds h w
  obtain ⟨i,j⟩ := bounds h v
  exact Prod.ext (by omega) (by omega)

theorem too_short (h : 3≤n) :
    ∃ w v, By n n w v ∧ ¬Same n w v := by
  let a := sample n (n-1) 3
  let b := sample n (n-1) 2
  have i : goal n a=(n-1,3) := onto (by omega) (by decide)
  have j : goal n b=(n-1,2) := onto (by omega) (by decide)
  refine ⟨a,b,?_,?_⟩
  · intro t l
    constructor
    · intro k
      have g := least h k
      rw [i] at g
      omega
    intro k
    have g := least h k
    rw [j] at g
    omega
  rw [exact (by omega : 0<n),← finish_eq (by omega : 0<n),i,j]
  simp

theorem exact_time (h : 3≤n) :
    (∀ w v, By n k w v → Same n w v) ↔ n+1≤k := by
  constructor
  · intro e
    obtain ⟨a,b,t,r⟩ := too_short h
    exact Classical.byContradiction fun d => r (e a b (fun _ m => t _ (by omega)))
  exact fun e _ _ u => enough (by omega) (fun _ z => u _ (by omega))

end Xinghan.Marked.Recall
