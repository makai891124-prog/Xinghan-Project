import FifteenTaskPlan

/-!
同一套五问同时保证见亮与还原全部单点答卷。对同一棵按回答继续的树，把实际回答从低位写入整数，尾零不造成冲突。
-/
namespace Xinghan.Marked.Listen.Hear.Task

open Q DASFoundations Tree Faces

variable {x y : State} {s : Physical} {d b : Table} {p : Probe} {n m : Nat}

theorem match_edge {l : List Border}
    (h : execute d (fixed (Faces.along l))=execute b (fixed (Faces.along l))) :
    ∀ e∈l, lamp (label e) (save d)=lamp (label e) (save b) := by
  rw [fixed_steps,fixed_steps] at h
  simp only [Faces.along,List.map_map,List.map_inj_left,Function.comp_apply] at h
  intro e i
  rw [← real_read,← real_read]
  exact h e i

theorem told : Relays fivePlan := by
  intro d b v w t
  exact (exact_see.mpr Faces.spanning) _ _ v w (match_edge t)

theorem light_budget (n m : Nat) :
    (∃ s, Single s ∧ Wins s ∧ Scores s n m) ↔ 5≤n ∧ 5≤m := by
  constructor
  · rintro ⟨s,h,u,q⟩
    obtain ⟨d,t,k,_⟩ := real_fifth (track_one h) u
    have b := q d t
    rw [length_bill h] at b
    omega
  rintro ⟨i,j⟩
  exact ⟨fivePlan,points,lit,uses i j⟩

def joinBits : List Bool → Nat
  | [] => 0
  | a::l => a.toNat+2*joinBits l

theorem ceiling (l : List Bool) : joinBits l < 2^l.length := by
  induction l with
  | nil => decide
  | cons a l ih =>
    rw [List.length_cons,Nat.pow_succ,joinBits]
    have := a.toNat_lt
    omega

theorem same_path (s : Physical)
    (u : joinBits (execute d s)=joinBits (execute b s)) : execute d s=execute b s := by
  induction s with
  | stop => simp only [execute,logBits]
  | fork p k ih =>
    have eq {v w : Bool} {x y : Nat}
        (t : v.toNat+2*x=w.toNat+2*y) : v=w ∧ x=y := by
      revert t;cases v <;> cases w <;> simp <;> omega
    simp only [execute,logBits,joinBits] at u ⊢
    obtain ⟨i,j⟩ := eq u
    rw [i] at j ⊢
    exact congrArg (List.cons _) (ih _ j)

end Xinghan.Marked.Listen.Hear.Task
