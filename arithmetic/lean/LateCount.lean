import LateRanks

namespace Xinghan.Late
open PrimeStep PeakDescent Orbit Absorb GapLift TwinGate PrimeRows Finset Filter
open scoped Classical

variable {p q r m x y z a b t N B H : ℕ} {c θ C : ℝ}

noncomputable def fights (H x : ℕ) : Finset ℕ :=
  (children H).filter fun y => ¬∃ z, Drain x z ∧ Drain y z

theorem count_fights (u : 0 < c) (cut : SeedCut c (r+m))
    (w : OpenAt r m H) :
    ∃ x ∈ children H, Closed c x ∧ (children H).card ≤
      ((range (H+1)).filter (shortage c)).card + (fights H x).card := by
  obtain ⟨x,y,f,g,t,_⟩ := w.witness
  have o : ¬Arrived (r+m) (H-1) x := fun a => w.2.2.1 (a.along t)
  have d := f.lt
  refine ⟨x,cm.mpr f,waiting u cut (by omega) o,?_⟩
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro z h
  have k := cm.mp h
  have j := k.lt
  by_cases a : Arrived (r+m) (H-1) z
  · exact mem_union_right _ (mem_filter.mpr ⟨h,separate f k o a⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),
    (waiting u cut (by omega) a).self.2⟩)

theorem many_fights (u : 0 < c) (cut : SeedCut c (r+m))
    (w : OpenAt r m H) (normal : ¬shortage c H)
    (lim : (((range (H+1)).filter (shortage c)).card:ℝ) ≤ C*(H:ℝ)^θ) :
    ∃ x ∈ children H, Closed c x ∧
      c*(H:ℝ) ≤ (C*(H:ℝ)^θ + ((fights H x).card:ℝ)) * Real.log (2*(H:ℝ))^2 := by
  obtain ⟨x,f,d,v⟩ := count_fights u cut w
  have t : 2 < H := by have := w.1.1; have := w.1.2.1.1; have := w.2.1;omega
  have j : (pairs (2*H):ℝ) ≤ 2*(C*(H:ℝ)^θ + ((fights H x).card:ℝ)) := by
    have a := (pc t).trans (Nat.mul_le_mul_left 2 v)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add lim le_rfl)
      (by norm_num : (0:ℝ) ≤ 2))
    exact_mod_cast a
  unfold shortage at normal
  have i := le_of_not_gt normal
  refine ⟨x,f,d,?_⟩
  linarith only [i,mul_le_mul_of_nonneg_right j (sq_nonneg (Real.log (2*(H:ℝ))))]

/-- Before the first strict opening of this root, the entire current
component still lies in the same small hereditary region. -/
theorem quiet (u : 0 < c) (cut : SeedCut c (r+m)) (l : m ≤ B)
    (f : First r m) (h : ¬Event B) (a : Link B m x) : Closed c x := by
  apply whole u cut l _ a
  intro t
  obtain ⟨H,k,z⟩ := first_open f t
  exact h ⟨r,m,H,k,z⟩

theorem tied_peak (u : 0 < c) (cut : SeedCut c (r+m))
    (f : First r m) (b : x < H) (t : Link (H-1) m x)
    (e : Fall H x) (h : ¬Event H) : Closed c H := by
  have l : m ≤ H := by
    by_cases a : m=x
    · omega
    have := t.starts a
    omega
  exact quiet u cut l f h (.up e le_rfl (t.mono (by omega)))

theorem aggregate (u : 0 < c) (h : SeedCut c p)
    (l : ∀ N : ℕ, 1 ≤ N →
      (((range (N+1)).filter (shortage c)).card:ℝ) ≤ C*(N:ℝ)^θ)
    (b : 1 ≤ B) {S : Finset ℕ}
    (a : ∀ x ∈ S, x ≤ B ∧ ∃ q ≥ p, ∃ H ≥ x, ¬Arrived q H x) :
    (S.card:ℝ) ≤ C*(B:ℝ)^θ := by
  have d : S ⊆ waiters p B := by
    intro x k
    have v := a x k
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le v.1),v.2⟩
  exact le_trans (by exact_mod_cast card_le_card d) (wait_count u h l b)

end Xinghan.Late

