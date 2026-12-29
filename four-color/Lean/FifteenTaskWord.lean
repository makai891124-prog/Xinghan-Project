import FifteenTaskLight

/-!
按收到的答案再选边，可以早停。若要求对每张真的旧表都能恢复完整单点答卷，即使自适应，至少需要五问。单点试验的总点数等于问数。
-/
namespace Xinghan.Marked.Listen.Hear.Task

open Q DASFoundations Tree Faces

variable {x y : State} {s : Physical} {d b : Table} {p : Probe} {n m : Nat}

def addr (d : Table) := Faces.address (Faces.read (save d))

theorem enough (n : Nat) :
    ∃ d : Table,n<31 → Second d ∧ addr d=n+1 := by
  by_cases u : n<31
  · have v := Faces.reverse (n:=n+1) (by omega)
    have t : card (n+1)≠Faces.zero := by
      intro m
      rw [m] at v
      have a : Faces.address Faces.zero=0 := rfl
      omega
    obtain ⟨x,p,q⟩ := (Faces.onto _).mpr t
    exact ⟨fill x,fun _ => by simp only [Second,addr,saved,p,q,v,and_self]⟩
  exact ⟨bare,fun h => (u h).elim⟩

theorem word_bound (u : Relays s)
    (t : ∀ d,Second d → (execute d s).length≤n) : 5≤n := by
  let f := fun k => Classical.choose (enough k)
  have a (k : Nat) (p : k<31) : Second (f k) ∧ addr (f k)=k+1 :=
    Classical.choose_spec (enough k) p
  have h : 31≤2^n := by
    apply Recall.cardinal (fun i => joinBits (execute (f i) s))
    · intro i v
      exact Nat.lt_of_lt_of_le (ceiling _) (Nat.pow_le_pow_right (by decide) (t _ (a i v).1))
    intro i v j w eq
    have p := a i v
    have q := a j w
    have e := u _ _ p.1 q.1 (same_path _ eq)
    have h : addr (f i)=addr (f j) := congrArg Faces.address ((dictionary p.1 q.1).mp e)
    omega
  apply Nat.le_of_not_gt
  intro k
  have d := Nat.pow_le_pow_right (by decide : 0<2) (show n≤4 by omega)
  omega

theorem answer_budget (n m : Nat) :
    (∃ s, Single s ∧ Relays s ∧ Scores s n m) ↔ 5≤n ∧ 5≤m := by
  constructor
  · rintro ⟨s,h,u,q⟩
    have a := word_bound (n:=n) u (fun d v => (q d v).1)
    have b := word_bound (n:=m) u (fun d v => (length_bill h d) ▸ (q d v).2)
    exact ⟨a,b⟩
  rintro ⟨i,j⟩
  exact ⟨fivePlan,points,told,uses i j⟩

end Xinghan.Marked.Listen.Hear.Task
