import FifteenWideExact

/-!
在新步骤之前允许任意多个旧的两行或三行消元。
-/
namespace Xinghan.Marked.Wide

open Q Pivot

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}
variable {a b h : List (List S)}

theorem prefix_value (c : Clean ls) (u : used (t++s) ls)
    (k : reduce t ls = some gs) (zero : ∀ i ∈ t, d i = 0)
    (e : degreeZero (t++s) ls d) : doubled (t++s) ls d = doubled s gs d := by
  induction t generalizing ls with
  | nil =>
    obtain rfl := Option.some.inj k
    rfl
  | cons x t ih =>
    rw [List.cons_append] at u e ⊢
    have z := zero x List.mem_cons_self
    have y : ∀ i ∈ t, d i = 0 := fun i m => zero _ (List.mem_cons_of_mem _ m)
    obtain ⟨w,v⟩ := split_used c u
    have sc := (split_clean c x).2
    rw [reduce] at k
    match a : (isolate x ls).1 with
    | [l,m] =>
      have drop : removeSeed x ls = some (0,(isolate x ls).2) := by
        rw [removeSeed,a]; rfl
      obtain ⟨j,r⟩ := take_square c e z drop
      rw [a] at k
      exact j.trans (ih sc v k y r)
    | [l,m,p] =>
      have drop : removeSeed x ls =
          some (0,cancelSeeds (l++m++p)::(isolate x ls).2) := by
        rw [removeSeed,a]; rfl
      rw [a] at w k
      obtain ⟨j,r⟩ := take_square c e z drop
      exact j.trans (ih (join_clean _ sc) (join_used w v) k y r)
    | [] | [_] | _::_::_::_::_ => rw [a] at k; contradiction

theorem extend (n : (t++(k++s)).Nodup) (c : Clean ls) (u : used (t++(k++s)) ls)
    (m : reduce t ls = some gs) (r : Exact k s gs h) : Exact (t++k) s ls h := by
  have le := (reduced c u m).2.2
  refine ⟨by rwa [List.append_assoc],by rwa [List.append_assoc],r.cols,r.clean,?_,?_⟩
  · rw [List.length_append]
    rw [r.count] at le
    omega
  intro d z p e
  have zt : ∀ i ∈ t, d i = 0 := fun _ j => z _ (List.mem_append_left _ j)
  have zk : ∀ i ∈ k, d i = 0 := fun _ j => z _ (List.mem_append_right _ j)
  rw [List.append_assoc] at e ⊢
  rw [prefix_value c u m zt e]
  apply r.value d zk p
  rw [degreeZero,Twig.dots_append,Twig.dots_zero zt,List.length_append] at e
  rw [degreeZero]
  omega

end Xinghan.Marked.Wide
