import FifteenTaskPaper

/-!
把目标与动作分开填写。八种试验的可行性都回到实际提问、可辨记忆或原表的定义。
-/
namespace Xinghan.Marked.Listen.Hear.Task

open Q DASFoundations Tree Faces

variable {x y : State} {s : Physical} {d b : Table} {p : Probe} {n m : Nat}

inductive Aim
  | memory
  | printed
  | light
  | answers
  | both
  | original
  | outside
  | singles
  deriving DecidableEq, Repr

def Limit (s : Physical) (n m : Nat) :=
  ∀ d, (execute d s).length≤n ∧ Fee.outlay s d≤m

def Possible (n m : Nat) : Aim → Prop
  | .memory => ∃ s, Floor.Meets s n m
  | .printed => ∃ l,scheme l ∧ l.length≤n ∧ paid l≤m
  | .light => ∃ s,Single s ∧ Wins s ∧ Scores s n m
  | .answers => ∃ s,Single s ∧ Relays s ∧ Scores s n m
  | .both => ∃ s,Single s ∧ Wins s ∧ Relays s ∧ Scores s n m
  | .original => ∃ s,ActualPaper s ∧ Limit s n m
  | .outside => ∃ s,Outer s ∧ Exact s ∧ Limit s n m
  | .singles => ∃ s,Single s ∧ SecondExact s ∧ Scores s n m

theorem bulk (n m : Nat) : Possible n m .printed ↔ 24≤n ∧ 54≤m := by
  obtain ⟨a,b,c,t⟩ := double_minimum
  constructor
  · rintro ⟨l,h,i,j⟩
    have := t l h
    omega
  rintro ⟨i,j⟩
  exact ⟨_,a,by omega,by omega⟩

theorem combined (n m : Nat) : Possible n m .both ↔ 5≤n ∧ 5≤m := by
  constructor
  · rintro ⟨s,h,i,_,q⟩
    exact (light_budget n m).mp ⟨s,h,i,q⟩
  rintro ⟨i,j⟩
  exact ⟨fivePlan,points,lit,told,uses i j⟩

def Stable : Aim → Prop
  | .original | .outside | .singles => False
  | .memory | .printed | .light | .answers | .both => True

def asks : Aim → Nat
  | .memory => 12
  | .printed => 24
  | .light | .answers | .both => 5
  | _ => 0

def cost (n : Nat) : Aim → Nat
  | .memory => if n≤12 then 24 else 23
  | .printed => 54
  | .light | .answers | .both => 5
  | _ => 0

theorem regions (n m : Nat) (goal : Aim) :
    Possible n m goal ↔ Stable goal ∧ asks goal≤n ∧ cost n goal≤m := by
  cases goal with
  | memory =>
    rw [Possible,Floor.frontier,Stable,asks,cost,true_and]
    split <;> omega
  | printed => rw [bulk,Stable,asks,cost,true_and]
  | light => rw [Possible,light_budget,Stable,asks,cost,true_and]
  | answers => rw [Possible,answer_budget,Stable,asks,cost,true_and]
  | both => rw [combined,Stable,asks,cost,true_and]
  | original => simp [Possible,Stable,impossible_raw]
  | outside =>
    rw [Possible,Stable]
    exact ⟨fun ⟨s,i,j,_⟩ => (impossible_outer s i j).elim,fun t => t.1.elim⟩
  | singles =>
    rw [Possible,Stable]
    exact ⟨fun ⟨s,i,j,_⟩ => (impossible_single s i j).elim,fun t => t.1.elim⟩

end Xinghan.Marked.Listen.Hear.Task
