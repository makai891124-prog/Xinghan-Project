import FifteenFiber

/-!
只从图与转向坐标选取标记。线性独立不是必需的，坐标可以冗余。
严格等价与严格的最短探针定理都不把「非零」当作无桥性推出的已知结论。
-/

namespace Xinghan.Marked
open Q
variable {E : Type} {n : Nat}

theorem center_total {s : List E} {b c k : E → P} (h : centered s b c k)
    {v : Star E} (t : onStar s v) : total v k = -(total v b + total v c) := by
  rw [total,total,total,← h _ t.1,← h _ t.2.1,← h _ t.2.2,← invp,← invp,
    twist (b v.1),twist (_+_) (_+_)]

theorem center_turn {s : List E} {b c k : E → P} (h : centered s b c k)
    {v : Star E} (t : onStar s v) : turn v k = -(turn v b + turn v c) := by
  rw [turn,turn,turn,← h _ t.1,← h _ t.2.1,← invp,invp (b v.2.1),twist (b v.1)]

theorem lock_test {fs : List (Star E)} (vs : Sites E n) (b c : E → P) :
    lock vs b (test fs) c ≠ 0 ↔ Proper fs c ∧ observes vs (fun v => turn v c = turn v b) := by
  rw [lock_value,bit_ne ((test_live fs c).1),test_one]

theorem lock_center {fs : List (Star E)} {s : List E} (hc : Covers s fs) {vs : Sites E n}
    (o : onGraph fs vs) (m : Determines fs vs)
    {b : E → P} (p : Proper fs b) {c k : E → P} (a : centered s b c k)
    (t : lock vs b (test fs) c ≠ 0) : lock vs b (test fs) k ≠ 0 := by
  obtain ⟨r,u⟩ := (lock_test ..).mp t
  have eq := same_turns m p r u
  have kt (v : Star E) (hv : v ∈ fs) : turn v k = turn v b := by
    rw [center_turn a (hc v hv),eq _ hv,pp,nn]
  apply (lock_test ..).mpr
  refine ⟨fun v hv => ?_,observe_mem o kt⟩
  apply (pass_split ..).mpr
  rw [center_total a (hc v hv),kt _ hv,((pass_split ..).mp (p v hv)).1,
    ((pass_split ..).mp (r v hv)).1,pp,nn]
  exact ⟨rfl,turn_nz _ _ (p v hv)⟩

variable [DecidableEq E]

theorem lock_odd (s : List E) (hs : s.Nodup) {fs : List (Star E)} (hc : Covers s fs)
    {vs : Sites E n} (o : onGraph fs vs) (m : Determines fs vs)
    {b : E → P} (p : Proper fs b) : read s (lock vs b (test fs)) bare = 1 := by
  have l := lock_live vs b (test_live fs)
  have h (c k : E → P) (a : centered s b c k) :
      lock vs b (test fs) c = lock vs b (test fs) k := by
    by_cases t : lock vs b (test fs) c ≠ 0
    · rw [(bit_ne (l _).1).mp t,(bit_ne (l _).1).mp (lock_center hc o m p a t)]
    have q : ¬ lock vs b (test fs) k ≠ 0 := fun e =>
      t (lock_center hc o m p (center_symm a) e)
    exact (Classical.byContradiction t).trans (Classical.byContradiction q).symm
  rw [odd_sum _ hs b _ h,← bit_ne (l _).1,lock_test]
  refine ⟨proper_mask s fs hc b p,observe_mem o (fun v hv => ?_)⟩
  obtain ⟨x,y,_⟩ := hc v hv
  simp [turn,mask,x,y]

omit [DecidableEq E] in
theorem choose_anchor {fs : List (Star E)} {v : Star E} (hv : v ∈ fs)
    (p : ∃ b, Proper fs b) : ∃ b, Proper fs b ∧ turn v b = .a := by
  obtain ⟨b,h⟩ := p
  rcases turns_choice (h v hv) with k|k
  · exact ⟨b,h,k⟩
  refine ⟨fun e => -b e,(test_one ..).mp ((test_neg ..).trans (test_ok _ _ h)),?_⟩
  rw [show turn v (fun e => -b e) = -turn v b by simp [turn,invp],k]
  rfl

theorem chart_iff (s : List E) (hs : s.Nodup) {fs : List (Star E)} (hc : Covers s fs)
    (v : Star E) (hv : v ∈ fs) (vs : Sites E n) (o : onGraph fs vs)
    (m : Determines fs (.cons v vs)) :
    (∃ x, Top (chart s fs v vs) x) ↔ ∃ c, Proper fs c := by
  constructor
  · rintro ⟨x,t⟩
    have w := (optimal_probe _ hs hc v hv vs o t).1
    exact (marked_iff _ hs _ hc).mp ⟨_,by rw [w]; exact one_nz⟩
  intro p
  apply top_exists
  obtain ⟨b,h,g⟩ := choose_anchor hv p
  apply Classical.byContradiction
  intro none
  have u : read s (lock vs b (cap v .a (test fs))) bare = 1 := by
    rw [← g]
    exact lock_odd s hs hc (vs := .cons v vs) ⟨hv,o⟩ m h
  have r : chart s fs v vs = mono vs (read s (cap v .a (test fs))) := by
    rw [chart,parity_eq s hs fs hc]
    unfold Z
    rw [select_read s hs _ (hc _ hv)]
  rw [r] at none
  exact one_nz (u.symm.trans (zero_lock s hs hc vs o b h (cap_live (test_live fs) _ _)
    (fun x e => none ⟨x,e⟩)))

theorem all_chart_iff (v : Star E) (fs : List (Star E)) :
    (∃ x, Top (chart (names (v::fs)) (v::fs) v (selectAll fs)) x) ↔
    ∃ c, Proper (v::fs) c :=
  chart_iff _ (names_nodup _) (names_cover _) v List.mem_cons_self _
    (all_in _ _ (fun _ h => List.mem_cons_of_mem _ h)) (all_determine (v::fs))

end Xinghan.Marked
