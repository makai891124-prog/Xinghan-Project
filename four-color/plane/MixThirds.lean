import MixPlane

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I J : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U : Set (Site G)} {u w : D → ℚ} {h : G.PlainCubic}
variable {M : D → Bool} {r s t : D → Pairing.Bit}

open Pairing


def third (_ : D) : ℚ := 1/3

lemma third_cut (h : G.PlainCubic) (U : Set (Site G)) :
    cut (net h) third U = (borderSize G U : ℚ) / 3 := by
  rw [cut,borderSize,Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  have j : (net h).out U x ↔ exiting G U x := Iff.rfl
  by_cases d : exiting G U x
  · rw [ite_eq_left (j.mpr d),ite_eq_left d]
    simp [third]
  rw [ite_eq_right (mt j.mp d),ite_eq_right d,Nat.cast_zero,zero_mul]

theorem thirds_on_plane (h : G.PlainCubic) (hp : G.PlanarBridgeless) :
    Mixed (net h) third := by
  apply decompose
  refine ⟨⟨fun x => by norm_num [third],fun _ => rfl,?_,?_⟩,?_⟩
  · intro x d
    exact False.elim (no_loop h hp x d)
  · intro i
    rw [←at_site G i,local_mass]
    norm_num [third]
  intro U g
  rw [third_cut,le_div_iff₀ (by norm_num : (0:ℚ)<3),one_mul]
  exact_mod_cast three_edges h hp g

def chosen (u : D → ℚ) (x : D) : Bool := decide (u x = 1)

omit [Fintype D] in
lemma chosen_iff : chosen u x = true ↔ u x = 1 := decide_eq_true_iff

theorem chosen_perfect (p : Integral (net h) u) : Perfect G (chosen u) := by
  refine ⟨?_,?_⟩
  · intro x
    have k : u (G.edge x) = u x := p.symm x
    simp [chosen,k]
  intro x
  have y := p.vertex (site G x)
  rw [local_mass] at y
  rcases p.binary x with a|a <;>
    rcases p.binary (G.node x) with b|b <;>
    rcases p.binary (G.node (G.node x)) with c|c <;>
    norm_num [a,b,c] at y <;> simp [chosen,oneOf,a,b,c]

end Marginal

end Xinghan.Plane
