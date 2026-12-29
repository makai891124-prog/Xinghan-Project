import FifteenPriorBest

/-!
设所有记忆权数之和为 N。最省的交卷方案恰用 5N 减去一张可早交答卷的最大总权。要求同时见亮则恰用 5N。
-/
namespace Xinghan.Marked.Listen.Hear.Prior

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task Mean

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}
variable {L R T : List Border}
variable {W : Weights}

theorem rebate (i : Single s) (j : Relays s) :
    5*size W≤pay W s+mass W (Mean.early s) := by
  rw [← basic_sum,pay,mass,← all_add]
  apply all_step
  intro x
  rw [← Int.mul_add]
  exact Int.mul_le_mul_of_nonneg_left (individual i j x) (Int.natCast_nonneg _)

theorem exact_pay (u : Eligible F) (W : Weights) :
    ∃ s,Single s ∧ Relays s ∧ pay W s+mass W (people F)=5*size W := by
  obtain ⟨s,i,j,t⟩ := realize (make_cut u.2 u.1) u.1
  refine ⟨s,i,j,?_⟩
  rw [← basic_sum,pay,mass,← all_add]
  apply congrArg all
  funext x
  rw [← Int.mul_add,t]

theorem benefit (i : Single s) (j : Relays s) (a : Highest W F) :
    mass W (Mean.early s)≤mass W (people F) := by
  by_cases k : ∃ x,Mean.early s x=true
  · obtain ⟨x,p⟩ := k
    rw [all_or_none i j p]
    obtain ⟨u,t⟩ := early_iff.mp p
    have y := may_save i j u t
    rw [saved] at y
    rw [Second,saved] at u
    exact a.2 _ ⟨(detected _).mp ⟨x,displays u⟩,needed y⟩
  exact mass_le (fun x h => (k ⟨x,h⟩).elim)

theorem word_minimum (h : Highest W F) :
    (∃ s,Single s ∧ Relays s ∧ pay W s=5*size W-mass W (people F)) ∧
    (∀ s,Single s → Relays s → 5*size W-mass W (people F)≤pay W s) := by
  obtain ⟨s,i,j,w⟩ := exact_pay h.1 W
  refine ⟨⟨s,i,j,by omega⟩,?_⟩
  intro s i j
  have := rebate (W:=W) i j
  have := benefit i j h
  omega

theorem both_minimum (W : Weights) :
    (Single fivePlan ∧ Wins fivePlan ∧ Relays fivePlan ∧ pay W fivePlan=5*size W) ∧
    (∀ s,Single s → Wins s → Relays s → 5*size W≤pay W s) := by
  have v : pay W fivePlan=5*size W := by
    rw [pay,← basic_sum]
    apply congrArg all
    funext x
    rw [minutes,fivePlan,fixed_steps,List.length_map]
    rfl
  refine ⟨⟨points,lit,told,v⟩,?_⟩
  intro s i a b
  rw [← v]
  apply less_time
  intro d k
  rw [fivePlan,fixed_steps,List.length_map]
  exact five_everywhere i b a k

end Xinghan.Marked.Listen.Hear.Prior
