import MixNarrow

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U W Z : Set (Site G)} {u v w : D → ℚ} {h : G.PlainCubic}
variable {a b c d e : I} {p : I → D}

open Pairing


def idle (h : G.PlainCubic) (u : D → ℚ) (U : Set (Site G)) :=
  (borderSize G U : ℚ) - cut (net h) u U

lemma idle_even (q : Integral (net h) u) (U : Set (Site G)) :
    ∃ j : ℕ, idle h u U = 2 * (j:ℚ) := by
  let a := ∑ x, paired G U x
  let b := ∑ x, internal (net h) u U x
  have c : 3*(U.ncard : ℚ) = (borderSize G U : ℚ) + 2 * a := by
    exact_mod_cast budget h U
  have d : (U.ncard : ℚ) = cut (net h) u U + 2*b := q.count U
  have la : a ≤ U.ncard + b := by
    have q1 : (a:ℚ) ≤ (U.ncard:ℚ) + b := by linarith only [c,d,cut_le_size q U]
    exact_mod_cast q1
  refine ⟨U.ncard+b-a,?_⟩
  rw [idle,Nat.cast_sub la,Nat.cast_add]
  linarith only [c,d]

lemma idle_sum (h : G.PlainCubic) (u : D → ℚ) (U : Set (Site G)) :
    idle h u U = ∑ x, if exiting G U x then 1 - u x else 0 := by
  rw [idle,borderSize,Nat.cast_sum,cut,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases d : exiting G U x
  · rw [ite_eq_left (show (net h).out U x from d),ite_eq_left d,ite_eq_left d,Nat.cast_one]
  rw [ite_eq_right (show ¬(net h).out U x from d),ite_eq_right d,ite_eq_right d,
    Nat.cast_zero,sub_zero]

lemma idle_zero (q : Integral (net h) u) (a : idle h u U = 0) :
    ∀ x, exiting G U x → u x = 1 := by
  rw [idle_sum] at a
  have c (x) (_ : x ∈ Finset.univ) : 0 ≤ if exiting G U x then 1 - u x else 0 := by
    split
    · rcases q.binary x with z|z <;> norm_num [z]
    exact le_rfl
  intro x d
  have j := (Finset.sum_eq_zero_iff_of_nonneg c).mp a x (Finset.mem_univ x)
  rw [ite_eq_left d] at j
  exact (sub_eq_zero.mp j).symm

end Marginal

end Xinghan.Plane
