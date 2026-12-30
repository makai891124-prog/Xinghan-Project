import MixThirdGoal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I J : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U : Set (Site G)} {u v w : D → ℚ} {h : G.PlainCubic}
variable {M : D → Bool} {r s t : D → Pairing.Bit}

open Pairing


variable {a b : ℚ}

variable {S T : Set (Site G)}

/-- Minimum odd cut after contracting the cycles outside a matching. -/
structure Bottleneck (h : G.PlainCubic) (u : D → ℚ) (U : Set (Site G)) : Prop where
  odd : Odd U.ncard
  shut : idle h u U = 0
  least : ∀ S : Set (Site G), Odd S.ncard → idle h u S = 0 → borderSize G U ≤ borderSize G S

theorem threshold (hp : G.PlanarBridgeless) (g : Integral (net h) u) (d : Bottleneck h u U)
    (z : 0 ≤ a) :
    Share h u a ↔ a ≤ price (borderSize G U) := by
  constructor
  · intro l
    exact (ceiling hp g z l.2.1).mp l _ d.odd d.shut
  intro e
  have f := three_edges h hp d.odd
  refine (ceiling hp g z (e.trans (price_lt f).le)).mpr ?_
  intro S o t
  exact e.trans (price_mono f (d.least _ o t))

lemma price_nn {m : ℕ} (k : 3 ≤ m) : 0 ≤ price m := by
  have z : (3:ℚ) ≤ m := by exact_mod_cast k
  exact div_nonneg (by linarith) (by linarith)

theorem attain_price (hp : G.PlanarBridgeless) (g : Integral (net h) u) (d : Bottleneck h u U) :
    Share h u (price (borderSize G U)) :=
  (threshold hp g d (price_nn (three_edges h hp d.odd))).mpr le_rfl

theorem bottleneck_or_third (hp : G.PlanarBridgeless) (g : Integral (net h) u) :
    (∃ U, Bottleneck h u U) ∨ Share h u (1/3) := by
  by_cases k : Share h u (1/3)
  · exact Or.inr k
  left
  have r := mt (full_share hp g).mpr k
  obtain ⟨S,e⟩ := not_forall.mp r
  obtain ⟨o,d⟩ := not_imp.mp e
  let F := Finset.univ.filter (fun T : Set (Site G) => Odd T.ncard ∧ idle h u T = 0)
  have p : S ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,o,not_not.mp d⟩
  obtain ⟨T,t,b⟩ := Finset.exists_min_image F (borderSize G) ⟨_,p⟩
  have q := (Finset.mem_filter.mp t).2
  exact ⟨T,q.1,q.2,fun V a c => b V (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,c⟩)⟩

end Marginal

end Xinghan.Plane
