import FifteenBranchReduce

/-!
重点是同时保留所有未来线性追问的最低代价。
如果主元在这次追问下无用，它不会改变读数。如果它太贵，所有不更贵的行在这一列都为零。
-/
namespace Xinghan.Marked.Branch

open Q

variable {D C : Type} {e p : Entry D C} {x : C} {rows : List (Entry D C)} {xs : List C}
structure Linear (f : (C → Q) → Q) : Prop where
  plus : ∀ a b, f (fun c => a c + b c) = f a + f b
  scale : ∀ r a, f (fun c => r * a c) = r * f a

variable {f : (C → Q) → Q}

theorem Linear.zero (h : Linear f) : f (fun _ => 0) = 0 := by
  simpa only [zero_mul] using h.scale 0 (fun _ => 0)

theorem record (l : Linear f) (h : First x rows p) (N : Nat)
    (no : ¬(p.cost ≤ N ∧ f p.row ≠ 0)) {a : Entry D C}
    (m : a ∈ rows) (v : a.cost ≤ N) :
    f (reduce x p a).row = f a.row := by
  simp only [reduce,l.plus,l.scale]
  by_cases pn : f p.row = 0
  · rw [pn,mul0,add0]
  have zw : a.row x = 0 := by
    by_cases zn : a.row x = 0
    · exact zn
    exact (no ⟨Nat.le_trans (h.2.2 _ m zn) v,pn⟩).elim
  rw [zw,zero_mul,zero_mul,add0]

/-- One retained list works simultaneously for *every* future linear question.
    A positive answer has an original tag at most as expensive as the witness. -/
theorem preserve (l : Linear f) (d : CoversRows xs rows)
    (m : e ∈ rows) (z : f e.row ≠ 0) :
    ∃ b ∈ rows, b.tag ∈ prune xs rows ∧ b.cost ≤ e.cost ∧ f b.row ≠ 0 := by
  induction xs generalizing rows e with
  | nil =>
    have bad : e.row = fun _ => 0 := by
      funext y
      rcases d y with r | ⟨_,k,_⟩
      · exact r e m
      cases k
    exact (z (by rw [bad,l.zero])).elim
  | cons x xs ih =>
    rw [prune]
    cases hp : pivot x rows with
    | none => exact ih (skip d hp) m z
    | some p =>
      have h := pivot_ready hp
      by_cases can : p.cost ≤ e.cost ∧ f p.row ≠ 0
      · exact ⟨_,h.1,List.mem_cons_self,can⟩
      have m' : reduce x p e ∈ rows.map (reduce x p) := List.mem_map_of_mem m
      obtain ⟨b,mb,q,w,hb⟩ := ih (clear d hp) m' (by rw [record l h e.cost can m (Nat.le_refl _)]; exact z)
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mb
      refine ⟨a,ma,List.mem_cons_of_mem _ q,w,?_⟩
      rw [← record l h e.cost can ma w]
      exact hb

end Xinghan.Marked.Branch
