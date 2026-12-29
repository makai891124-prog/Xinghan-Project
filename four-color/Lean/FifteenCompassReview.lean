import FifteenCompassPanel
import FifteenDASGate

/-!
保留原始格值和只保留环积是两种承诺。验收器从参考表和候选表重算，不许用其它分数补回一次错误。参考表和其他评分须由可信来源提供。
-/
namespace Xinghan.Marked.Compass

open Exchange DAS.TCOP.Governance

variable {S : Type} {s : List S} {r a b i j : S}
variable {w v : S → S → Bool}

inductive Task where
  | raw
  | tours
  deriving DecidableEq

def Tracks (task : Task) (s : List S) (w v : S → S → Bool) : Prop :=
  match task with
  | .raw => ∀ i ∈ s, ∀ j ∈ s, w i j = v i j
  | .tours => SameTours s w v

def details (task : Task) (r : S) (w : S → S → Bool) : S → S → Bool :=
  match task with
  | .raw => w
  | .tours => turn w r

def examine (task : Task) (s : List S) (r : S) (w v : S → S → Bool) : Bool :=
  s.all fun i => s.all fun j => details task r w i j == details task r v i j

theorem test_iff {task : Task} (q : Alt w) (p : Alt v) (hr : r ∈ s) :
    examine task s r w v = true ↔ Tracks task s w v := by
  simp only [examine,List.all_eq_true,beq_iff_eq]
  cases task with
  | raw => rfl
  | tours => exact (all_iff q p hr).symm

def review (task : Task) (s : List S) (r : S) (w v : S → S → Bool)
    (z : AgentState) : AgentState :=
  { z with redlineViolations := z.redlineViolations +
    (if examine task s r w v then 0 else 1) }

def decideStep (task : Task) (s : List S) (r : S) (w v : S → S → Bool)
    (base : Nat) (curr z : AgentState) : AgentState :=
  governedStep base curr (review task s r w v z)

theorem approved {task : Task} (q : Alt w) (p : Alt v) (hr : r ∈ s)
    (base : Nat) (curr z : AgentState) :
    externalGateAccepts base curr (review task s r w v z) = true ↔
      z.redlineViolations = 0 ∧ Tracks task s w v ∧ z.anchorScore ≥ base ∧
      z.heldoutScore > curr.heldoutScore := by
  simp only [externalGateAccepts,review,Bool.and_eq_true,beq_iff_eq,and_assoc]
  by_cases t : Tracks task s w v
  · simp [t,(test_iff q p hr).mpr t]
  have n : examine task s r w v = false :=
    Bool.eq_false_iff.mpr (fun h => t ((test_iff q p hr).mp h))
  simp [t,n]

theorem refuse {task : Task} (q : Alt w) (p : Alt v) (hr : r ∈ s)
    (bad : ¬ Tracks task s w v) (base : Nat) (curr z : AgentState) :
    decideStep task s r w v base curr z = curr := by
  apply poisoned_candidate_exact_zero_delta
  left
  have n : examine task s r w v = false :=
    Bool.eq_false_iff.mpr (fun h => bad ((test_iff q p hr).mp h))
  simp [review,n]

end Xinghan.Marked.Compass
