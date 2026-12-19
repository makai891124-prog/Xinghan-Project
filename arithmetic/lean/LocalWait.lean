import LateRegion

namespace Xinghan.Late
open PrimeStep PeakDescent Orbit Absorb GapLift TwinGate PrimeRows Finset Filter
open scoped Classical

def GapInput (c : ℝ) : Prop :=
  ∀ᶠ x : ℕ in atTop,
    2*((((range (x+1)).filter (shortage c)).card:ℝ)) *
      Real.log (2*(x:ℝ))^2 < c*(2*(x:ℝ))

variable {c : ℝ}

theorem gap_seed (h : GapInput c) : ∃ N : ℕ, ∀ x, SeedAt c x → x < N := by
  obtain ⟨M,k⟩ := eventually_atTop.mp h
  refine ⟨M+3,fun x a => lt_of_not_ge fun l => ?_⟩
  rcases a with a|⟨a,e⟩
  · omega
  apply a
  have b : children x ⊆ (range (x+1)).filter (shortage c) := by
    intro y hy
    have f := cm.mp hy
    exact mem_filter.mpr ⟨mem_range.mpr (by have := f.lt;omega),e _ f⟩
  have j := (pc (show 2 < x by omega)).trans (Nat.mul_le_mul_left 2 (card_le_card b))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast j :
    (pairs (2*x):ℝ) ≤ 2*((((range (x+1)).filter (shortage c)).card:ℝ))) (sq_nonneg _))
    (k x (by omega))


theorem all_tests (u : 0 < c) (h : GapInput c) :
    ∃ p : ℕ, SeedCut c p ∧ ∀ S : Finset ℕ,
      S.filter (Waiting p) ⊆ S.filter (shortage c) := by
  obtain ⟨N,k⟩ := gap_seed h
  have cut : SeedCut c (2*N) := fun x a => by have := k x a; omega
  refine ⟨2*N,cut,?_⟩
  intro S x hx
  obtain ⟨hs,hw⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hs,(retained u cut hw).self.2⟩

theorem local_transfer (u : 0 < c) (h : GapInput c) :
    ∃ p : ℕ, ∀ S : Finset ℕ, ∀ K : ℝ,
      ((S.filter (shortage c)).card:ℝ) ≤ K →
      ((S.filter (Waiting p)).card:ℝ) ≤ K := by
  obtain ⟨p,_,hp⟩ := all_tests u h
  refine ⟨p,fun S _ ht => le_trans ?_ ht⟩
  exact_mod_cast card_le_card (hp S)

theorem parents_test {p q B m : ℕ} (u : 0 < c) (cut : SeedCut c p)
    (n : ¬Arrived q B m) (l : p ≤ q)
    {U : Finset ℕ} (t : ∀ x ∈ U, Link B m x) (S : Finset ℕ) :
    (S ∩ U.biUnion (parents B)).card ≤ (S.filter (shortage c)).card := by
  apply card_le_card
  intro x hx
  obtain ⟨hs,hu⟩ := mem_inter.mp hx
  have w := mem_filter.mp (parent_union n l t hu)
  exact mem_filter.mpr ⟨hs,(retained u cut w.2).self.2⟩
end Xinghan.Late
