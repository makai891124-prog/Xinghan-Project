import FifteenTaskWindow

/-!
输入一张非空的备选题意清单。如果判词不同，返回两项冲突及其见证。若在 12 问 23 点处只得到一个判词，任意两项预算下都各有共同判词。
-/
namespace Xinghan.Marked.Listen.Hear.Task

open Q DASFoundations Tree Faces

variable {x y : State} {s : Physical} {d b : Table} {p : Probe} {n m : Nat}

inductive Reply
  | clear (a : Ruling)
  | ask (u v : Aim)
  deriving DecidableEq, Repr

def checkAll (n m : Nat) (a : Aim) : List Aim → Reply
  | [] => .clear (evaluate n m a)
  | b::bs =>
    if evaluate n m a=evaluate n m b then checkAll n m a bs else .ask a b

def Reason (n m : Nat) (goals : List Aim) : Reply → Prop
  | .clear r => ∀ a∈goals,Correct n m a r
  | .ask u v => u∈goals ∧ v∈goals ∧ evaluate n m u≠evaluate n m v

theorem faithful (n m : Nat) (a : Aim) (l : List Aim) :
    Reason n m (a::l) (checkAll n m a l) := by
  induction l with
  | nil => simpa [checkAll,Reason] using says n m a
  | cons b l ih =>
    rw [checkAll]
    split
    next h =>
      cases z : checkAll n m a l with
      | clear r =>
        rw [z] at ih
        intro t u
        rcases List.mem_cons.mp u with x|x
        · exact ih t (by simp [x])
        rcases List.mem_cons.mp x with x|x
        · rw [x]
          exact (certified ..).mp (h.symm.trans ((certified ..).mpr (ih a List.mem_cons_self)))
        exact ih t (List.mem_cons_of_mem _ x)
      | ask u v =>
        rw [z] at ih
        simp [Reason] at ih ⊢
        grind
    next h => simp [Reason,h]

theorem cannot_share {l : List Aim} {r : Ruling} {u v : Aim}
    (f : Reason n m l (.ask u v)) (g : Reason n m l (.clear r)) : False :=
  f.2.2 (((certified ..).mpr (g u f.1)).trans ((certified ..).mpr (g v f.2.1)).symm)

theorem all_budgets {a : Aim} {l : List Aim} {r : Ruling}
    (f : checkAll 12 23 a l=.clear r) (n m : Nat) :
    Reason n m (a::l) (.clear (family n m r)) := by
  have e := faithful 12 23 a l
  rw [f] at e
  intro t u
  apply (certified ..).mp
  have k : classify t=r := (certified ..).mpr (e t u)
  rw [one_check t,k]

theorem change :
    checkAll 26 60 .memory [.printed]=.clear .works ∧
    checkAll 12 23 .memory [.printed]=.ask .memory .printed ∧
    checkAll 13 23 .memory [.printed]=.ask .memory .printed ∧
    evaluate 13 23 .memory=.works ∧ evaluate 13 23 .printed=.questions := by decide

end Xinghan.Marked.Listen.Hear.Task
