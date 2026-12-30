import MixSigned

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I J : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U : Set (Site G)} {u w : D → ℚ} {h : G.PlainCubic}
variable {M : D → Bool} {r s t : D → Pairing.Bit}

open Pairing


variable [Fintype J] {Uj : J → Set (Site G)} {f : J → D → Bit}
variable {c : J → ℚ} {a : ℚ}


theorem critical_family (hp : G.PlanarBridgeless) (ok : ∀ j, OddTest G (f j))
    (bound : expense h f third ≤ 1) {j : J}
    (k : Admissible h u) (low : cut (net h) u (footprint G (f j)) ≠ 1)
    (high : cut (net h) u (footprint G (f j)) ≠ (borderSize G (footprint G (f j)) : ℚ)) :
    Passes G f := by
  by_contra n
  exact high ((extreme hp ok bound n k j).resolve_left low)

theorem signed_family (hp : G.PlanarBridgeless) (ok : ∀ j, OddTest G (f j))
    (bound : (∑ j, price (borderSize G (footprint G (f j)))) ≤ 1)
    (d : Signed h) : Passes G f := by
  by_cases ex : ∃ j, 3 < borderSize G (footprint G (f j))
  · obtain ⟨j,z⟩ := ex
    obtain ⟨u,k,b,c⟩ := signed_middle d z
    exact critical_family hp ok (by rw [expense_mean];exact bound) k b c
  apply many_tests h hp ok
  have e (j) : borderSize G (footprint G (f j)) = 3 :=
    (le_of_not_gt (not_exists.mp ex j)).antisymm ((ok j).three_spokes h hp)
  simp [cheap,e,price_three]

theorem six_fives (hp : G.PlanarBridgeless) (ok : ∀ j, OddTest G (f j))
    (m : ∀ j, borderSize G (footprint G (f j)) = 5) (b : Fintype.card J ≤ 6)
    (d : Signed h) : Passes G f := by
  refine signed_family hp ok ?_ d
  have l : (Fintype.card J : ℚ) ≤ 6 := by exact_mod_cast b
  simp only [m,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [show price 5 = 1/6 by norm_num [price]]
  linarith

end Marginal

end Xinghan.Plane
