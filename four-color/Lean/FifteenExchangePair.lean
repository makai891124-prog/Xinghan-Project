import FifteenWideDark

/-!
固定空盘，只留下两张一点盘。逐行选择只可能按两个方向命中它们。
-/
namespace Xinghan.Marked.Exchange

open Q Pivot Wide

variable {S : Type} [DecidableEq S]
variable {a b c d x y : S} {l k s t : List S} {ls gs : List (List S)}

def mark (s : List S) (a b i : S) : Nat :=
  if i ∈ s then (if a = i ∨ b = i then 1 else 2) else 0

def light (t s : List S) (ls : List (List S)) (a b : S) : Bool :=
  decide (coefficient (t++s) ls (mark s a b) = 1)

theorem symm_light (t s : List S) (ls : List (List S)) (a b : S) :
    light t s ls a b = light t s ls b a := by
  have h : mark s a b = mark s b a := by funext i; simp [mark,or_comm]
  rw [light,light,h]

theorem positive (a b : S) : ∀ i ∈ s, 0 < mark s a b i := by
  intro i e
  rw [mark,ite_eq_left e]
  split <;> decide

theorem zeroes (n : (t++s).Nodup) (a b : S) : ∀ i ∈ t, mark s a b i = 0 := by
  intro i e
  have h : i ∉ s := fun m => (List.pairwise_append.mp n).2.2 i e i m rfl
  simp [mark,h]

theorem raised_pair (ne : a ≠ b) (i : S) (m : i ∈ s) :
    raiseAt b (raiseAt a (mark s a b)) i = 2 := by
  by_cases u : a = i
  · subst i; simp [raiseAt,mark,m,ne]
  by_cases v : b = i
  · subst i; simp [raiseAt,mark,m,ne,Ne.symm ne]
  simp [raiseAt,mark,m,u,v,Ne.symm u,Ne.symm v]

omit [DecidableEq S] in
theorem full_weight (l : List S) (w : S → Nat) (f : ∀ i ∈ l, w i = 2) :
    timesUsed l w = 2*l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [timesUsed,f _ List.mem_cons_self,ih (fun _ m => f _ (List.mem_cons_of_mem _ m)),
        List.length_cons]
    omega

theorem mark_total (n : s.Nodup) (ia : a ∈ s) (ib : b ∈ s) (e : a ≠ b) :
    timesUsed s (mark s a b) + 2 = 2*s.length := by
  have v := full_weight s _ (raised_pair e)
  rw [uses_raised _ n ib,uses_raised _ n ia] at v
  exact v

theorem two_slots (ia : a ∈ s) (ib : b ∈ s) (e : a ≠ b) (i j : S) :
    coefficient s [] (raiseAt j (raiseAt i (mark s a b))) =
      if (a=i ∧ b=j) ∨ (a=j ∧ b=i) then 1 else 0 := by
  rw [coefficient]
  have h : ∀ p ∈ s, raiseAt b (raiseAt a (mark s a b)) p = 2 := raised_pair e
  have g : ∀ p ∈ s, raiseAt a (raiseAt b (mark s a b)) p = 2 := by
    have k : mark s a b = mark s b a := by funext p; simp [mark,or_comm]
    rw [k]
    exact raised_pair (Ne.symm e)
  have w : (s.all fun p => decide (raiseAt j (raiseAt i (mark s a b)) p = 2)) = true ↔
      (a=i ∧ b=j) ∨ (a=j ∧ b=i) := by
    simp only [List.all_eq_true,decide_eq_true_eq]
    constructor
    · intro v
      have r := v a ia
      have t := v b ib
      simp [raiseAt,mark,e,Ne.symm e,ia,ib] at r t
      split at r <;> split at r <;> split at t <;> split at t <;> simp_all
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact h
    exact g
  simp only [w]

end Xinghan.Marked.Exchange
