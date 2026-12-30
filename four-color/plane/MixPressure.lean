import MixCharge

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I J : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U : Set (Site G)} {u w : D → ℚ} {h : G.PlainCubic}
variable {M : D → Bool} {r s t : D → Pairing.Bit}

open Pairing


def pressure (h : G.PlainCubic) (u : D → ℚ) (U : Set (Site G)) : ℚ :=
  charge (net h) u U (borderSize G U)

def price (m : ℕ) : ℚ := ((m : ℚ)/3-1)/((m:ℚ)-1)

lemma price_lt {m : ℕ} (d : 3 ≤ m) : price m < 1/3 := by
  have b : 3 ≤ (m:ℚ) := by exact_mod_cast d
  rw [price,div_lt_iff₀ (by linarith : 0 < (m:ℚ)-1)]
  linarith

lemma price_three : price 3 = 0 := by norm_num [price]

lemma pressure_third (h : G.PlainCubic) (U : Set (Site G)) :
    pressure h third U = price (borderSize G U) := by
  rw [pressure,charge,third_cut,price]

lemma pressure_nn (hp : G.PlanarBridgeless) (g : Integral (net h) u) (o : Odd U.ncard) :
    0 ≤ pressure h u U :=
  charge_nn g o (le_trans (by decide) (three_edges h hp o))

lemma pressure_full (h : G.PlainCubic) (hp : G.PlanarBridgeless) (o : Odd U.ncard)
    (s : ∀ x, exiting G U x → chosen u x = true) : pressure h u U = 1 := by
  have k : cut (net h) u U = (borderSize G U : ℚ) := by
    rw [cut,borderSize,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    have j : (net h).out U x ↔ exiting G U x := Iff.rfl
    by_cases d : exiting G U x
    · rw [ite_eq_left (j.mpr d),ite_eq_left d,Nat.cast_one,chosen_iff.mp (s x d)]
    rw [ite_eq_right (mt j.mp d),ite_eq_right d,Nat.cast_zero]
  have d : 3 ≤ (borderSize G U : ℚ) := by exact_mod_cast three_edges h hp o
  rw [pressure,charge,k,div_self (by linarith : (borderSize G U : ℚ) - 1 ≠ 0)]

theorem failure_cost (hp : G.PlanarBridgeless) (g : Integral (net h) u)
    (a : OddTest G r) (n : ¬hits G (chosen u) r) : pressure h u (footprint G r) = 1 :=
  pressure_full h hp (a.odd_foot h) (a.saturated h (chosen_perfect g) n)

end Marginal

end Xinghan.Plane
