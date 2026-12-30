import MixMany

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I J : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U : Set (Site G)} {u w : D → ℚ} {h : G.PlainCubic}
variable {M : D → Bool} {r s t : D → Pairing.Bit}

open Pairing


theorem three_tests (h : G.PlainCubic) (hp : G.PlanarBridgeless)
    (a : OddTest G r) (b : OddTest G s) (c : OddTest G t) :
    ∃ M, Perfect G M ∧ Gates3 G M ∧ hits G M r ∧ hits G M s ∧ hits G M t := by
  let f : Option Bool → D → Bit := fun j =>
    match j with
    | none => r
    | some false => s
    | some true => t
  have g (j : Option Bool) : OddTest G (f j) := by
    rcases j with _|(_|_)
    · exact a
    · exact b
    exact c
  obtain ⟨M,x,y,z⟩ := at_most_three h hp g (by simp)
  exact ⟨M,x,y,z none,z (some false),z (some true)⟩

theorem five_fives {J : Type} [Fintype J] (h : G.PlainCubic) (hp : G.PlanarBridgeless)
    {f : J → D → Bit} (ok : ∀ j, OddTest G (f j))
    (m : ∀ j, borderSize G (footprint G (f j)) = 5) (d : Fintype.card J ≤ 5) :
    ∃ M, Perfect G M ∧ Gates3 G M ∧ ∀ j, hits G M (f j) := by
  apply many_tests h hp ok
  have b : (Fintype.card J : ℚ) ≤ 5 := by exact_mod_cast d
  unfold cheap
  simp only [m,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [show price 5 = 1/6 by norm_num [price]]
  linarith

theorem budget_cover {J : Type} [Fintype J] (h : G.PlainCubic) (hp : G.PlanarBridgeless)
    {f : J → D → Bit} (ok : ∀ j, OddTest G (f j)) (small : cheap G f)
    (cover : ∀ M, Perfect G M → Gates3 G M →
      (∀ j, hits G M (f j)) → ∀ r, OddTest G r → hits G M r) : G.FourColorable := by
  obtain ⟨M,p,t,b⟩ := many_tests h hp ok small
  exact (mate_iff h hp.planar).mpr ⟨M,p,(blocks_all h.plain M).mpr (cover _ p t b)⟩

end Marginal

end Xinghan.Plane
