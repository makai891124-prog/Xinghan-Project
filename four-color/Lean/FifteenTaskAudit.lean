import FifteenTaskJudge

/-!
只把问数临时设成 12，点数设成 23，四种判词同时出现。两项任务在这个预算上同判，当且仅当在所有预算上都同判。
-/
namespace Xinghan.Marked.Listen.Hear.Task

open Q DASFoundations Tree Faces

variable {x y : State} {s : Physical} {d b : Table} {p : Probe} {n m : Nat}

def classify (g : Aim) : Ruling := evaluate 12 23 g

def family (n m : Nat) : Ruling → Ruling
  | .dots => evaluate n m .memory
  | .questions => evaluate n m .printed
  | .works => evaluate n m .answers
  | .blind => .blind

theorem one_check (g : Aim) (n m : Nat) :
    evaluate n m g=family n m (classify g) := by cases g <;> rfl

theorem represents (a b : Aim) :
    classify a=classify b ↔ ∀ n m, evaluate n m a=evaluate n m b := by
  constructor
  · intro h u v
    rw [one_check a,one_check b,h]
  intro h
  exact h 12 23

theorem transfer {a b : Aim} (t : classify a=classify b) (n m : Nat) :
    Possible n m a ↔ Possible n m b := by
  rw [← works_iff,← works_iff,(represents _ _).mp t]

def Separates (n m : Nat) := ∀ a b : Aim, evaluate n m a=evaluate n m b →
    ∀ i j,evaluate i j a=evaluate i j b

theorem lower (f : Separates n m) : 12≤n := by
  apply Nat.le_of_not_gt
  intro k
  have e : evaluate n m .memory=evaluate n m .printed := by
    have p : n<24 := by omega
    simp [evaluate,openTo,asks,k,p]
  have q := f _ _ e 12 23
  exact (by decide : evaluate 12 23 .memory≠evaluate 12 23 .printed) q

theorem higher (f : Separates n m) : n<24 := by
  apply Nat.lt_of_not_ge
  intro k
  have p : 12<n := by omega
  by_cases t : m<23
  · have e : evaluate n m .memory=evaluate n m .printed := by
      simp [evaluate,openTo,asks,cost,show ¬n<12 by omega,show ¬n<24 by omega,
        show ¬n≤12 by omega,t,show m<54 by omega]
    exact (by decide : evaluate 12 23 .memory≠evaluate 12 23 .printed) (f _ _ e 12 23)
  have e : evaluate n m .memory=evaluate n m .light := by
    simp [evaluate,openTo,asks,cost,show ¬n<12 by omega,show ¬n<5 by omega,
      show ¬n≤12 by omega,t,show ¬m<5 by omega]
  exact (by decide : evaluate 12 23 .memory≠evaluate 12 23 .light) (f _ _ e 12 23)

end Xinghan.Marked.Listen.Hear.Task
