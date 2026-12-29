import FifteenTaskAudit

/-!
给出全部可区分四种预算响应的测试点。再给一个相反方向的实际例子。两个任务虽然在所有预算上同判，一套始终见亮的做法却不能还原所有答卷。
-/
namespace Xinghan.Marked.Listen.Hear.Task

open Q DASFoundations Tree Faces

variable {x y : State} {s : Physical} {d b : Table} {p : Probe} {n m : Nat}

theorem bottom (f : Separates n m) : 5≤m := by
  have a := lower f
  apply Nat.le_of_not_gt
  intro k
  have e : evaluate n m .memory=evaluate n m .light := by
    have t : m<cost n .memory := by rw [cost]; split <;> omega
    simp only [evaluate,openTo,asks,show ¬n<12 by omega,show ¬n<5 by omega,ite_false,t,
      ite_true]
    simp [cost,k]
  exact (by decide : evaluate 12 23 .memory≠evaluate 12 23 .light) (f _ _ e 12 23)

theorem top_fee (f : Separates n m) : m<cost n .memory := by
  have a := lower f
  have b := bottom f
  apply Nat.lt_of_not_ge
  intro h
  have e : evaluate n m .memory=evaluate n m .light := by
    have t : ¬m<cost n .memory := by omega
    simp only [evaluate,openTo,asks,show ¬n<12 by omega,show ¬n<5 by omega,ite_false,t,
      ite_true]
    simp [cost,show ¬m<5 by omega]
  exact (by decide : evaluate 12 23 .memory≠evaluate 12 23 .light) (f _ _ e 12 23)

theorem window (n m : Nat) :
    Separates n m ↔ 12≤n ∧ n<24 ∧ 5≤m ∧ m<cost n .memory := by
  constructor
  · exact fun f => ⟨lower f,higher f,bottom f,top_fee f⟩
  rintro ⟨a,b,c,d⟩
  have same (g : Aim) : evaluate n m g=classify g := by
    cases g <;> simp only [evaluate,openTo,asks,ite_true,ite_false,
      show ¬n<12 by omega,show ¬n<5 by omega,b,d] <;>
      first | rfl | (simp [cost,show ¬m<5 by omega]; rfl)
  intro u v e
  exact (represents ..).mp ((same u).symm.trans (e.trans (same v)))

theorem budget_test : Separates 12 23 := (window 12 23).mpr (by decide)

theorem hidden (n m : Nat) :
    evaluate n m .light=evaluate n m .answers ∧
    evaluate n m .answers=evaluate n m .both := ⟨rfl,rfl⟩

theorem task_mismatch : Wins Faces.plan ∧ Single Faces.plan ∧ ¬Relays Faces.plan := by
  refine ⟨short_plan.1,?_,?_⟩
  · have line (l : List Probe) (h : ∀ p∈l,fee p=1) : Single (stopAt l) := by
      induction l with
      | nil => exact True.intro
      | cons p l ih =>
        refine ⟨h p List.mem_cons_self,?_⟩
        intro z
        cases z
        · exact ih (fun y t => h y (List.mem_cons_of_mem _ t))
        exact True.intro
    exact line _ (by rw [← history (Faces.along basis)]; exact short_plan.2.1)
  intro u
  let a := fill (back 8)
  let b := fill (back 17)
  have i : Second a := by rw [Second,show a=fill (back 8) by rfl,saved];rfl
  have j : Second b := by rw [Second,show b=fill (back 17) by rfl,saved];rfl
  have v : execute a Faces.plan = execute b Faces.plan := by
    rw [shape_real,shape_real,show a=fill (back 8) by rfl,show b=fill (back 17) by rfl,saved,saved]
    rfl
  have q := u a b i j v (wire 0) rfl
  rw [show a=fill (back 8) by rfl,show b=fill (back 17) by rfl,saved,saved] at q
  have d : true=false := q
  cases d

end Xinghan.Marked.Listen.Hear.Task
