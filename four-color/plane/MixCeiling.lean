import MixShare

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

lemma room_two (g : Integral (net h) u) (d : idle h u U ≠ 0) :
    cut (net h) u U + 2 ≤ (borderSize G U : ℚ) := by
  obtain ⟨j,e⟩ := idle_even g U
  have t : j ≠ 0 := fun w => d (by rw [e,w];norm_num)
  have q : (1:ℚ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr t
  unfold idle at e
  linarith only [e,q]

theorem ceiling (hp : G.PlanarBridgeless) (g : Integral (net h) u)
    (z : 0 ≤ a) (b : a ≤ 1/3) :
    Share h u a ↔ ∀ U : Set (Site G), Odd U.ncard → idle h u U = 0 →
      a ≤ price (borderSize G U) := by
  have k (S : Set (Site G)) (o : Odd S.ncard) (t : idle h u S = 0) :
      a ≤ price (borderSize G S) ↔
        a * (cut (net h) u S - 1) ≤ (borderSize G S : ℚ)/3 - 1 := by
    have d : 3 ≤ (borderSize G S : ℚ) := by exact_mod_cast three_edges h hp o
    have w := sub_eq_zero.mp t
    rw [price,le_div_iff₀ (by linarith : 0 < (borderSize G S : ℚ)-1),←w]
  rw [share_iff hp g z b]
  refine ⟨fun t S o e => (k _ o e).mpr (t S o),?_⟩
  intro t S o
  by_cases e : idle h u S = 0
  · exact (k _ o e).mp (t _ o e)
  have q := mul_le_mul_of_nonneg_right b (sub_nonneg.mpr (g.feasible.lower S o))
  linarith only [q,room_two g e]

theorem full_share (hp : G.PlanarBridgeless) (g : Integral (net h) u) :
    Share h u (1/3) ↔ ∀ U : Set (Site G), Odd U.ncard → idle h u U ≠ 0 := by
  rw [ceiling hp g (by norm_num) le_rfl]
  exact ⟨fun r S o e => (price_lt (three_edges h hp o)).not_ge (r S o e),
    fun r S o e => (r S o e).elim⟩

end Marginal

end Xinghan.Plane
