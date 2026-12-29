import FifteenRibbonAnchors

/-!
若汇总为一，每组至少一个非中心位置有点。每组选一个达到此下界。匹配边上的点不收费，单次求值不一定也有同样的下界。
-/
namespace Xinghan.Marked.Ribbon

open Q Needle Compass

variable {E : Type} {fs : List (Star E)} {M L T s : List E}
variable {x y z u v : E} {b c d : E → P}
variable [DecidableEq E]

def marks (fs : List (Star E)) (M : List E) (d : E → P) :=
  (names fs).filter fun e => decide (e∉M ∧ d e≠.z)

theorem hit (m : Matching fs M) (a : Roots fs M L)
    (u : Needle.pool (score fs) M d=1) (i : x∈L) :
    ∃ y∈marks fs M d, Group fs M x y := by
  apply Classical.byContradiction
  intro g
  apply ((criterion m a d).mp u).2 _ i
  apply dark
  intro y e
  by_cases j : Group fs M x y
  · have t : d y=.z := by
      apply Classical.byContradiction
      intro f
      exact g ⟨y,List.mem_filter.mpr ⟨e,decide_eq_true
        ⟨empty_slot j (a.actual x i).2,f⟩⟩,j⟩
    rw [t,ztimes]
  rw [sign_off j,timesz]

omit [DecidableEq E] in
theorem mapped {f : E → E} (a : L.Nodup)
    (t : ∀ x∈L, ∀ y∈L, f x=f y → x=y) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp a
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih v (fun i a j b => t i (List.mem_cons_of_mem _ a) j (List.mem_cons_of_mem _ b))⟩
    intro h
    obtain ⟨y,s,c⟩ := List.mem_map.mp h
    exact u ((t _ (List.mem_cons_of_mem _ s) _ List.mem_cons_self c) ▸ s)

theorem lower_bound (m : Matching fs M) (a : Roots fs M L)
    (u : Needle.pool (score fs) M d=1) : L.length ≤ (marks fs M d).length := by
  have k (x : E) : ∃ y, x∈L → y∈marks fs M d ∧ Group fs M x y := by
    by_cases i : x∈L
    · obtain ⟨y,t⟩ := hit m a u i
      exact ⟨y,fun _ => t⟩
    exact ⟨x,fun e => False.elim (i e)⟩
  let f := fun x => Classical.choose (k x)
  have r (x : E) := Classical.choose_spec (k x)
  have w : (L.map f).Nodup := by
    apply mapped a.simple
    intro x i y j e
    have h : Group fs M x (f x) := (r x i).2
    rw [e] at h
    exact a.apart x i y j (meet h (back (r y j).2))
  have z : L.map f ⊆ marks fs M d := by
    intro y h
    obtain ⟨x,i,rfl⟩ := List.mem_map.mp h
    exact (r x i).1
  simpa using w.length_le_of_subset z

theorem optimal (m : Matching fs M) (a : Roots fs M L) (e : Even fs M) :
    Needle.pool (score fs) M (seed L)=1 ∧
    (marks fs M (seed L)).length=L.length ∧
    ∀ d, Needle.pool (score fs) M d=1 → L.length≤(marks fs M d).length := by
  have f := (exact_seed m a).mpr e
  refine ⟨f,Nat.le_antisymm ?_ (lower_bound m a f),fun _ => lower_bound m a⟩
  apply (List.Nodup.sublist (List.filter_sublist) (names_nodup fs)).length_le_of_subset
  intro y h
  have u := (of_decide_eq_true (List.mem_filter.mp h).2).2
  exact Classical.byContradiction (fun t => u (ite_eq_right t))

end Xinghan.Marked.Ribbon
