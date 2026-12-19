import BurstSeed

namespace Xinghan.Orbit
open PrimeStep PeakDescent CutRange Finset Filter
open scoped Classical

noncomputable def doors (B y : ℕ) := (parents B y).filter Ground

variable {B x y m r : ℕ}

theorem keep_parents (B y : ℕ) :
    (parents B y).card ≤ (doors B y).card + (scans B).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  by_cases g : Ground x
  · exact mem_union_left _ (mem_filter.mpr ⟨hx,g⟩)
  exact mem_union_right _ (dark_sub B (dm.mpr ⟨(pm.mp hx).1,g⟩))

theorem mixed_door (h : ¬Ground y) (hx : x ∈ doors B y) : x ≤ B ∧ Mixed x := by
  obtain ⟨u,g⟩ := mem_filter.mp hx
  obtain ⟨b,e⟩ := pm.mp u
  exact ⟨b,Classical.byContradiction fun hn => h (branchGround hn g e)⟩

theorem terminal_door (h : Terminal m) (hm : m ≠ 0) (hx : x ∈ doors B m) :
    Collision x := by
  obtain ⟨u,g⟩ := mem_filter.mp hx
  refine ⟨m,0,h,fun y f => ?_,hm,.cons (pm.mp u).2 (.stop _),g⟩
  have := f.lt
  omega

theorem bound_all (p : ∀ k, Plenty k) (f : FewBound) {θ : ℝ} (ht : 83/641 < θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℕ, 1 ≤ B → ∀ y : ℕ,
      ((parents B y).card : ℝ) ≤ ((doors B y).card : ℝ) + K*(B:ℝ)^θ := by
  obtain ⟨K,hK,u⟩ := cumulative (seed_plenty p) f ht
  refine ⟨K,hK,fun b hb n => ?_⟩
  have hh : ((parents b n).card : ℝ) ≤ ((doors b n).card : ℝ) + (scans b).card :=
    by exact_mod_cast keep_parents b n
  exact hh.trans (add_le_add le_rfl (u b hb))

theorem more_than_core (h : ¬Ground y) (hB : (scans B).card < (parents B y).card) :
    Cap B y ∧ ∃ r ≤ B, ¬JoinAt r := by
  have hE : Entry B y := ⟨h,lt_of_le_of_lt
    ((card_filter_le _ _).trans (card_le_card (dark_sub B))) hB⟩
  refine ⟨(restore (.enter hE)).1,?_⟩
  by_contra! g
  exact (local_test.mp g).1 _ hE

/-- A sufficient condition only for the *reach* side. Failure of
Goldbach itself may still create genuine conflicting peaks. -/
theorem weak_parent_supply (p : ∀ k, Plenty k) (f : FewBound) {θ : ℝ} (ht : 83/641 < θ)
    (h : ∀ m, 2 < m → ¬Split m → ∀ K : ℝ, 0 < K →
      ∃ B : ℕ, 1 ≤ B ∧ K*(B:ℝ)^θ < ((parents B m).card : ℝ)) :
    ∀ x, PrimeReach x := by
  obtain ⟨K,hK,hb⟩ := cumulative (seed_plenty p) f ht
  intro x
  by_cases g : Ground x
  · exact (g.cap le_rfl).ambient
  obtain ⟨m,d,hm,hs⟩ := stuck g
  obtain ⟨B,u,v⟩ := h m hm hs K hK
  have hcnt : (scans B).card < (parents B m).card := by exact_mod_cast (hb B u).trans_lt v
  have hng : ¬Ground m := fun a => hs (a.split hm)
  have z := (more_than_core hng hcnt).1
  exact (d.backward (le_max_left x B) (z.mono (le_max_right _ _))).ambient

theorem bridge_power (p : ∀ k, Plenty k) (f : FewBound) {θ : ℝ} (ht : 83/641 < θ)
    (h : ∀ m, 2 < m → ¬Split m → ∀ K : ℝ, 0 < K →
      ∃ B : ℕ, 1 ≤ B ∧ K*(B:ℝ)^θ < ((parents B m).card : ℝ)) :
    (BinaryGoldbach ↔ ParallelogramRigidity) ↔ ∀ B y, ¬ Entry B y := by
  have hr := weak_parent_supply p f ht h
  rw [iff_true_intro (rigidity_of_reach hr),iff_true, global_test hr]

end Xinghan.Orbit

