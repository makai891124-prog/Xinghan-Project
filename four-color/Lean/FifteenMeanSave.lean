import FifteenMeanLeaf

/-!
恢复答卷共要至少 399 问，同时保证见亮则要 405 问。后一个界由五道预先写好的问题达到。
-/
namespace Xinghan.Marked.Listen.Hear.Mean

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}

def basic (x : State) := if x.total=P.b then (5 : Int) else 0

theorem standard : all basic=405 := by
  have a : basic=fun x => 5*yes (dimmed [] x) := by
    funext x
    by_cases e : x.total=P.b <;> simp [e,basic,dimmed,yes]
  rw [a]
  have h : all (fun x => 5*yes (dimmed [] x))=5*cards (dimmed []) := by
    simp only [all,four_scale,tri_scale,cards]
  rw [h,beginning]
  rfl

theorem individual (i : Single s) (j : Relays s) (x : State) :
    basic x≤minutes s x+yes (early s x) := by
  by_cases k : x.total=.b
  · have t := four_needed i j (d:=fill x) (by rwa [Second,saved])
    simp [basic,minutes,yes,early,k]
    split <;> omega
  simp [basic,minutes,yes,early,k]

theorem allowance (i : Single s) (j : Relays s) :
    405≤total s+cards (early s) := by
  rw [← standard,total,cards,← all_add]
  exact all_step (individual i j)

theorem relay_min (i : Single s) (j : Relays s) : 399≤total s := by
  have := allowance i j
  have := up_to_six i j
  omega

theorem both_min (i : Single s) (j : Relays s) (w : Wins s) :
    405≤total s := by
  have a : cards (early s)=0 := by
    apply zero_count
    intro x u
    obtain ⟨v,k⟩ := early_iff.mp u
    exact short_dark i j v k (w _ v)
  have t := allowance i j
  omega

theorem fits_both : Single fivePlan ∧ Wins fivePlan ∧ Relays fivePlan ∧
    total fivePlan=405 := by
  refine ⟨points,lit,told,?_⟩
  have h : minutes fivePlan=basic := by
    funext x
    rw [minutes,fivePlan,fixed_steps,List.length_map]
    rfl
  exact (congrArg all h).trans standard

end Xinghan.Marked.Listen.Hear.Mean
