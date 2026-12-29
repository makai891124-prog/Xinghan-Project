import FifteenMeanRuns

/-!
任何在第 2 组保证见亮的单点策略，对 81 种记忆各运行一次，至少要问 143 次。另证见亮就停的策略不会在亮后多问。
-/
namespace Xinghan.Marked.Listen.Hear.Mean

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}

theorem first_four (one : Single s) (h : Wins s) :
    ∃ a b c p ts,track s=a::b::c::p::ts := by
  have v := paid_lower _ (track_one one) ((wins _).mp h)
  match i : track s with
  | a::b::c::p::ts => exact ⟨a,b,c,p,ts,rfl⟩
  | [] | [_] | [_,_] | [_,_,_] => simp [i] at v

theorem hunt_min (one : Single s) (h : Wins s) : 143≤total s := by
  apply Int.le_trans _ (cost_min h)
  obtain ⟨a,b,c,p,t,i⟩ := first_four one h
  have u := track_one one
  rw [singleOnly,i] at u
  have j : fee a=1 := u _ (by simp)
  have k : fee b=1 := u _ (by simp)
  have m : fee p=1 := u _ (by simp)
  have w : ∀ q∈[a,b,c],fee q=1 := fun q f => u _ (by simp at f ⊢;grind)
  have bnd := next_two (U:=[a,b,c]) (by simp) w m
  have two := at_two j k
  simp only [fiveSum,before,i,List.take_succ_cons,List.take_zero,beginning,after_one j]
  simp only [List.cons_append,List.nil_append] at bnd
  omega

theorem finish (U : List Probe) (d : Table) :
    (execute d (stopAt U)).length≤U.length := by
  induction U with
  | nil => simp [stopAt,execute,logBits]
  | cons p U ih =>
    rw [stopAt,execute,logBits,List.length_cons,List.length_cons]
    cases z : high (askAt d p)
    · exact Nat.succ_le_succ ih
    simp [logBits]

theorem instant (d : Table) (u : true∈(execute d (stopAt U)).take n) :
    (execute d (stopAt U)).length≤n := by
  induction n generalizing U with
  | zero => simp at u
  | succ n ih =>
    cases U with
    | nil => simp [stopAt,execute,logBits] at u
    | cons p U =>
      rw [stopAt,execute,logBits,List.take_succ_cons,List.mem_cons] at u
      rw [stopAt,execute,logBits,List.length_cons]
      cases z : high (askAt d p)
      · rw [z] at u
        exact Nat.succ_le_succ (ih (U:=U) (u.resolve_left (by decide)))
      simp [logBits]


theorem stop_count (h : U.length≤5) : total (stopAt U)≤fiveSum (stopAt U) := by
  rw [← joined_count]
  apply all_step
  intro x
  have t (n : Nat) : meter (stopAt U) x n=1 ∨
      (meter (stopAt U) x n=0 ∧ minutes (stopAt U) x≤(n:Int)) := by
    cases v : before (stopAt U) n x with
    | false =>
      refine .inr ⟨by simp [meter,v,yes],?_⟩
      unfold minutes
      split
      next i =>
        have y : true∈(execute (fill x) (stopAt U)).take n := by
          apply Classical.byContradiction
          intro r
          exact (by decide : false≠true) (v.symm.trans (heard.mpr ⟨i,r⟩))
        have := instant _ y
        omega
      omega
    | true => exact .inl (by simp [meter,v,yes])
  have w : minutes (stopAt U) x≤5 := by
    have := finish U (fill x)
    unfold minutes
    split <;> omega
  have := t 0;have := t 1;have := t 2;have := t 3;have := t 4
  unfold first_five
  omega

theorem one_per_stop (c : ∀ p∈U,fee p=1) : Single (stopAt U) := by
  induction U with
  | nil => exact True.intro
  | cons p U ih =>
    refine ⟨c p List.mem_cons_self,?_⟩
    intro z
    cases z
    · exact ih (fun q t => c q (List.mem_cons_of_mem _ t))
    exact True.intro

end Xinghan.Marked.Listen.Hear.Mean
