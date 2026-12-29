import FifteenPivotOne

/-!
两点变量已经占满。在所有行中直接划掉这一列，不消去任一行。
-/
namespace Xinghan.Marked.Pivot

open Q

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}

def shed (x : S) (ls : List (List S)) := ls.map fun r => r.erase x

theorem shed_keeps (x : S) (ls : List (List S)) : (shed x ls).length = ls.length := by
  rw [shed,List.length_map]

theorem shed_used (n : Clean ls) (u : used (x::s) ls) : used s (shed x ls) := by
  intro r i j m
  obtain ⟨q,k,rfl⟩ := List.mem_map.mp i
  exact (List.mem_cons.mp (u _ k j (List.mem_of_mem_erase m))).resolve_left
    (fun a => (n q k).not_mem_erase (a ▸ m))

theorem shed_clean (x : S) (n : Clean ls) : Clean (shed x ls) := by
  intro r i
  obtain ⟨q,k,rfl⟩ := List.mem_map.mp i
  exact (n _ k).erase _

theorem sum_skip {A : Type} (n : l.Nodup) (f g : S → A → Q) (r : A)
    (k : f x r = 0) (e : ∀ i, i ≠ x → f i r = g i r) :
    aggregate l f r = aggregate (l.erase x) g r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨j,b⟩ := List.nodup_cons.mp n
    by_cases eq : a = x
    · subst a
      rw [List.erase_cons_head,aggregate,k,zero_add]
      exact aggregate_ext _ _ _ _ (fun i m => e _ (fun w => j (w ▸ m)))
    rw [List.erase_cons_tail (by simpa using eq),aggregate,aggregate,e _ eq,ih b]

theorem skip_two (n : Clean ls) (s : List S) (k : d x = 2) :
    coefficient (x::s) ls d = coefficient s (shed x ls) d := by
  induction ls generalizing d with
  | nil => simp [coefficient,shed,k]
  | cons a l ih =>
    have c : Clean l := fun _ m => n _ (List.mem_cons_of_mem _ m)
    change coefficient _ _ _ = coefficient s (a.erase x :: shed x l) d
    rw [coefficient,coefficient]
    apply sum_skip (n _ List.mem_cons_self)
    · exact above List.mem_cons_self (by simp [raiseAt,k]) l
    intro i m
    exact ih c (by simp [raiseAt,k,Ne.symm m])

theorem shed_degree (k : d x = 2) (a : degreeZero (x::s) ls d) :
    degreeZero s (shed x ls) d := by
  rw [degreeZero,timesUsed,k,List.length_cons] at a
  rw [degreeZero,shed_keeps]
  omega

theorem sweep_two (f : x ∉ s) (n : s.Nodup) (c : Clean ls) (u : used (x::s) ls)
    (k : d x = 2) (a : degreeZero (x::s) ls d) :
    doubled (x::s) ls d = doubled s (shed x ls) d := by
  rw [closed_coefficient _ (List.nodup_cons.mpr ⟨f,n⟩) _ u _ a,skip_two c _ k,
    closed_coefficient _ n _ (shed_used c u) _ (shed_degree k a)]

end Xinghan.Marked.Pivot
