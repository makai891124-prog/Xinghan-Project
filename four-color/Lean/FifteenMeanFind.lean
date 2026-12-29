import FifteenMeanLast

/-!
给出达到一百四十三问的实际提问树。到第一次亮就停，同一份记忆上的时间用实际问数计算。
-/
namespace Xinghan.Marked.Listen.Hear.Mean

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}

def find := stopAt pattern

theorem hit : Wins find := by
  rw [wins,find,history]
  exact enough

theorem hit_count : total find=143 := by
  have f := hunt_min (one_per_stop own) hit
  apply Int.le_antisymm _ f
  apply Int.le_trans (stop_count (by change 5≤5;exact Nat.le_refl _))
  have l0 : cards (before find 0)=81 := by rw [before,List.take_zero,beginning]
  have l1 : cards (before find 1)=41 := by
    rw [before,find,history]
    exact after_one (p:=wire 0) rfl
  have l2 : cards (before find 2)=14 := by rw [before,find,history];exact chosen_two
  have l3 : cards (before find 3)≤5 := by
    rw [before,find,history]
    change cards (dimmed (Faces.along stage))≤5
    rw [dim_face]
    exact bound_three
  have l4 : cards (before find 4)≤2 := by rw [before,find,history]; exact four_bound
  change fiveSum find≤143
  rw [fiveSum,l0,l1,l2]
  omega

theorem fastest : Single find ∧ Wins find ∧ total find=143 ∧
    (∀ s,Single s → Wins s → total find≤total s) :=
  ⟨one_per_stop own,hit,hit_count,fun _ k h => by rw [hit_count]; exact hunt_min k h⟩

end Xinghan.Marked.Listen.Hear.Mean
