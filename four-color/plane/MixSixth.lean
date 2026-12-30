import MixThree

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I J : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U : Set (Site G)} {u w : D → ℚ} {h : G.PlainCubic}
variable {M : D → Bool} {r s t : D → Pairing.Bit}

open Pairing


def rest (u : D → ℚ) (x : D) := (2 - u x)/5

lemma cut_le_size (g : Integral (net h) u) (U : Set (Site G)) :
    cut (net h) u U ≤ (borderSize G U : ℚ) := by
  rw [cut,borderSize,Nat.cast_sum]
  apply Finset.sum_le_sum
  intro x _
  have j : (net h).out U x ↔ exiting G U x := Iff.rfl
  by_cases d : exiting G U x
  · rw [ite_eq_left (j.mpr d),ite_eq_left d,Nat.cast_one]
    rcases g.binary x with e|e <;> norm_num [e]
  rw [ite_eq_right (mt j.mp d),ite_eq_right d,Nat.cast_zero]

lemma sixth_cut (h : G.PlainCubic) (u : D → ℚ) (U : Set (Site G)) :
    cut (net h) (rest u) U = (2*(borderSize G U : ℚ) - cut (net h) u U)/5 := by
  rw [cut,cut,borderSize,Nat.cast_sum,Finset.mul_sum,←Finset.sum_sub_distrib,
    div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  have j : (net h).out U x ↔ exiting G U x := Iff.rfl
  by_cases d : exiting G U x
  · rw [ite_eq_left (j.mpr d),ite_eq_left (j.mpr d),ite_eq_left d,Nat.cast_one,
      mul_one,rest,div_eq_mul_inv]
  rw [ite_eq_right (mt j.mp d),ite_eq_right (mt j.mp d),ite_eq_right d,Nat.cast_zero]
  ring

lemma rest_load (hp : G.PlanarBridgeless) (g : Integral (net h) u) :
    UnitLoad (net h) (rest u) := by
  constructor
  · intro x
    rcases g.binary x with e|e <;> norm_num [rest,e]
  · intro x
    rw [rest,g.symm]
    rfl
  · intro x b
    exact False.elim (no_loop h hp x b)
  intro i
  rw [←at_site G i,local_mass]
  have e := g.vertex (site G (atSite G i))
  rw [local_mass] at e
  unfold rest
  linarith only [e]

lemma at_least_five (h : G.PlainCubic) (hp : G.PlanarBridgeless)
    (o : Odd U.ncard) (z : borderSize G U ≠ 3) : 5 ≤ borderSize G U := by
  have b := budget h U
  have e := three_edges h hp o
  rw [Nat.odd_iff] at o
  omega

theorem sixth (hp : G.PlanarBridgeless) (g : Integral (net h) u)
    (r : Restrained h third u) : Feasible (net h) (rest u) := by
  refine ⟨rest_load hp g,?_⟩
  intro S o
  rw [sixth_cut]
  by_cases z : borderSize G S = 3
  · have t := r _ o (by rw [third_cut,z];norm_num)
    rw [t,z]
    norm_num
  have m : 5 ≤ (borderSize G S : ℚ) := by exact_mod_cast at_least_five h hp o z
  linarith only [cut_le_size g S,m]

end Marginal

end Xinghan.Plane
