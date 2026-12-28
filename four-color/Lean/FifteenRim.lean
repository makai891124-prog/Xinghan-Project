import FifteenPeel

/-!
剩余 d 颗点时，检查两份历史的权函数之和。
只看次数超过 3n-d 的完整系数，恰在门槛上的只看迹。
等价表述使用加法不等式，避免自然数减法的截断。
-/

namespace Xinghan.Marked
open Q
variable {n d : Nat} {l : Cloud n} {allow : (Points n → Q) → Prop}

def reducedRows (l : Cloud n) :=
  (l.map Prod.fst).Nodup ∧ ∀ p c, (p,c) ∈ l → underFour p ∧ c ≠ 0

def hiddenAt (l : Cloud n) (d : Nat) := bounded l d ∧ baseTop l d

theorem largest_row (l : Cloud n) :
    l = [] ∨ ∃ p c, (p,c) ∈ l ∧ ∀ t u, (t,u) ∈ l → wt t ≤ wt p := by
  induction l with
  | nil => exact .inl rfl
  | cons a l ih =>
    obtain ⟨t,u⟩ := a
    right
    rcases ih with rfl|⟨p,c,m,k⟩
    · exact ⟨t,u,List.mem_cons_self,by simp⟩
    by_cases ord : wt t ≤ wt p
    · refine ⟨p,c,List.mem_cons_of_mem _ m,?_⟩
      intro q v e
      rcases List.mem_cons.mp e with eq|b
      · cases eq; exact ord
      exact k q v b
    refine ⟨t,u,List.mem_cons_self,?_⟩
    intro q v e
    rcases List.mem_cons.mp e with eq|b
    · cases eq; exact Nat.le_refl _
    have w := k q v b
    omega

theorem cloud_leading (a : reducedRows l) : l = [] ∨ ∃ k p c, leading l k p c := by
  rcases largest_row l with h|⟨p,c,m,k⟩
  · exact .inl h
  have v := a.2 p c m
  have eq := fill_size p v.1
  right
  refine ⟨wt (fillThree p),p,c,a.1,?_,m,eq,v.2⟩
  intro t u b
  have ord := k t u b
  exact ⟨(a.2 t u b).1,by omega⟩

theorem hidden_pay (h : hiddenAt l d) {f : Points n → Q} (a : Pay n d f) :
    echo (sense l f) = 0 := pay_critical h.1 h.2 a

theorem hidden_iff (a : Actual allow) (r : reducedRows l) :
    hiddenAt l d ↔ ¬ hitsAt l allow d := by
  constructor
  · rintro h ⟨t,rfl,u,z⟩
    have q := pay_inputs t (fun f m => a.affine f (u f m))
    exact one_nz (z.symm.trans (hidden_pay h q))
  intro miss
  rcases cloud_leading r with rfl|⟨k,p,c,b⟩
  · simp [hiddenAt,bounded,baseTop]
  have low : d ≤ k := by
    apply Nat.le_of_not_gt
    intro e
    exact miss (actual_pad a (actual_next a b) (by omega))
  constructor
  · intro t u m
    have q := b.2.1 t u m
    have w := q.2
    exact ⟨q.1,by omega⟩
  intro t u m eq
  have w := (b.2.1 t u m).2
  have e : d = k := by omega
  apply Classical.byContradiction
  intro bad
  apply miss
  exact (exact_limit a b).mpr ⟨by omega,fun s => False.elim (bad (s t u m (by omega)))⟩

theorem hidden_shrink (h : hiddenAt l d) {b : Nat} (a : b ≤ d) : hiddenAt l b := by
  refine ⟨?_,?_⟩
  · intro p c m
    obtain ⟨s,t⟩ := h.1 p c m
    exact ⟨s,by omega⟩
  intro p c m e
  have v := (h.1 p c m).2
  exact h.2 p c m (by omega)

end Xinghan.Marked
