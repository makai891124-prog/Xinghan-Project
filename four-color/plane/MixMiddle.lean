import MixRoutes

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U W Z : Set (Site G)} {u v w : D → ℚ} {h : G.PlainCubic}
variable {a b c d e : I} {p : I → D}

open Pairing


open Fin.CommRing
variable {f g l r : D → Bit}


theorem no_polar_five (h : G.PlainCubic) (hp : G.PlanarBridgeless)
    (k : borderSize G U = 5) : ¬ Polar h U := by
  intro t
  obtain ⟨p,q⟩ := bank_five k
  obtain ⟨u,m⟩ := has_wide hp q k t
  have n := has_narrow hp q k t
  choose F z using trace_exists hp.planar n
  have r := get_routes hp.planar q m (by simp) n z
  have s := routes_other hp.planar q m (by simp) n z
  have j := trace_triangle h.plain q z
  have y : FiveApart (0:Fin 5) 1 2 3 4 := by
    unfold FiveApart Different
    norm_num
  obtain ⟨i,l,a,b⟩ := common_pair r s j y
  obtain ⟨w,v,e⟩ := common_middle q m (by simp) a b
  rcases t w v with g|g <;> linarith

lemma range_five (k : borderSize G U = 5) (g : Integral (net h) u) :
    cut (net h) u U = 1 ∨ cut (net h) u U = 3 ∨ cut (net h) u U = 5 := by
  have o : Odd U.ncard := by
    have b := budget h U
    rw [Nat.odd_iff]
    omega
  have l := g.feasible.lower _ o
  obtain ⟨j,d⟩ := idle_even g U
  rw [idle,k,Nat.cast_ofNat] at d
  have y : (j:ℚ) ≤ 2 := by linarith only [d,l]
  have z : j ≤ 2 := by exact_mod_cast y
  rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with v|v|v
  · right;right
    rw [v,Nat.cast_zero] at d
    linarith
  · right;left
    rw [v,Nat.cast_one] at d
    linarith
  left
  rw [v,Nat.cast_ofNat] at d
  linarith

/-- Every cut of size five admits the intermediate value, while all
    odd cuts of size three remain tight. -/
theorem middle_five (h : G.PlainCubic) (hp : G.PlanarBridgeless)
    (k : borderSize G U = 5) :
    ∃ u, Admissible h u ∧ cut (net h) u U = 3 := by
  by_contra n
  apply no_polar_five h hp k
  intro u a
  rcases range_five k a.1 with e|e|e
  · exact Or.inl e
  · exact False.elim (n ⟨u,a,e⟩)
  exact Or.inr e

end Marginal

end Xinghan.Plane
