import FifteenMeanPath

/-!
恢复单点答卷，任何一条路至少四问。能在第四问交卷的输入全走同一条全灭路径，只能有一张答卷，背后至多六种记忆。
-/
namespace Xinghan.Marked.Listen.Hear.Mean

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}

theorem no_light (h : true∉execute d s) (k : true∉execute b s) :
    execute d s=execute b s := by
  induction s with
  | stop => simp [execute,logBits]
  | fork p n ih =>
    simp only [execute,logBits,List.mem_cons,not_or] at h k ⊢
    have i : high (askAt d p)=false := Bool.eq_false_iff.mpr (Ne.symm h.1)
    have j : high (askAt b p)=false := Bool.eq_false_iff.mpr (Ne.symm k.1)
    rw [i] at h ⊢
    rw [j] at k ⊢
    exact congrArg (List.cons false) (ih false h.2 k.2)

theorem four_needed (i : Single s) (j : Relays s) (u : Second d) :
    4≤(execute d s).length := by
  apply Nat.le_of_not_gt
  intro t
  have q := short_dark i j u (by omega)
  obtain ⟨p,h,v⟩ := physical d u
  have cost : fee p=1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl
  have z : Hits (p::track s) := by
    intro b e
    by_cases a : true∈execute b s
    · obtain ⟨p',k,w⟩ := (first_hit ..).mp a
      exact ⟨_,List.mem_cons_of_mem _ k,w⟩
    have w := j d b u e (no_light q a) p cost
    rw [actual] at v
    exact ⟨p,List.mem_cons_self,by rw [actual,← w,v]⟩
  have c := paid_lower _ (fun p' a => (List.mem_cons.mp a).elim
    (fun r => by rw [r,cost]) (track_one i p')) z
  rw [List.length_cons,← delayed _ _ q] at c
  omega

def early (s : Physical) : Event :=
  fun x => decide (x.total=P.b) && decide ((execute (fill x) s).length≤4)

theorem early_iff : early s x=true ↔ Second (fill x) ∧ (execute (fill x) s).length≤4 := by
  simp [early,Second,saved]

theorem early_same (i : Single s) (j : Relays s) (p : early s x=true) (q : early s y=true) :
    Faces.Same x y := by
  obtain ⟨w,t⟩ := early_iff.mp p
  obtain ⟨k,a⟩ := early_iff.mp q
  have v := j _ _ w k (no_light (short_dark i j w t) (short_dark i j k a))
  rwa [saved,saved] at v

theorem subset_word (i : Single s) (j : Relays s) (p : early s x=true) :
    Holds (early s) (people (picture x)) := by
  have a : x.total=.b := of_decide_eq_true (Bool.and_eq_true_iff.mp p).1
  intro y q
  have b : y.total=.b := of_decide_eq_true (Bool.and_eq_true_iff.mp q).1
  rw [lives,← spelled,root_agrees]
  exact ⟨b,((dictionary a b).mp (early_same i j p q)).symm⟩

theorem up_to_six (i : Single s) (j : Relays s) : cards (early s)≤6 := by
  by_cases u : ∃ x, early s x=true
  · obtain ⟨x,p⟩ := u
    have t := smaller _ _ (subset_word i j p)
    have m := possible_counts (picture x)
    dsimp only at m
    omega
  rw [zero_count (fun x h => u ⟨x,h⟩)]
  decide

end Xinghan.Marked.Listen.Hear.Mean
