import MixExtreme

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


/-- A signed list may include cancellation. Every term obeys the tight cuts. -/
def Signed (h : G.PlainCubic) : Prop :=
  ∃ (K : Type) (_fi : Fintype K) (z : K → ℤ) (A : K → D → ℚ),
    (∑ k, z k) = 3 ∧ (∀ k, Admissible h (A k)) ∧
      (∀ x, ∑ k, (z k : ℚ) * A k x = 1)

omit [Fintype J] in
lemma signed_cut {K : Type} [Fintype K] {z : K → ℤ} {A : K → D → ℚ}
    (e : ∀ x, ∑ k, (z k : ℚ) * A k x = 1) (h : G.PlainCubic) (U : Set (Site G)) :
    ∑ k, (z k : ℚ) * cut (net h) (A k) U = (borderSize G U : ℚ) := by
  simp only [cut,Finset.mul_sum,borderSize,Nat.cast_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have j : (net h).out U x ↔ exiting G U x := Iff.rfl
  by_cases d : exiting G U x
  · simp only [j.mpr d,ite_true,d,Nat.cast_one,e]
  simp [mt j.mp d,d]

omit [Fintype D] [Fintype J] in
lemma no_integer {m : ℕ} (a : 3 < m) (z : ℤ)
    (e : (m:ℤ) = 3 + z*((m:ℤ) - 1)) : False := by
  have k : (3:ℤ) < (m:ℤ) := by exact_mod_cast a
  rcases le_or_gt z 0 with d|d
  · have l := mul_nonpos_of_nonpos_of_nonneg d (by linarith : 0 ≤ (m:ℤ)-1)
    linarith
  have t := le_mul_of_one_le_left (by linarith : 0 ≤ (m:ℤ)-1) (show (1:ℤ) ≤ z by omega)
  linarith

omit [Fintype D] in
lemma signed_gap {m : ℕ} (a : 3 < m) {z : J → ℤ} {r : J → ℚ} (n : ∑ j, z j = 3)
    (t : (∑ j, (z j : ℚ) * r j) = (m : ℚ))
    (f : ∀ j, r j = 1 ∨ r j = (m:ℚ)) : False := by
  let b := fun j => if r j = 1 then (0:ℤ) else z j
  have e (j) : (z j : ℚ) * r j = (z j : ℚ) + (b j : ℚ)*((m:ℚ)-1) := by
    by_cases k : r j = 1
    · simp [b,k]
    rw [show b j = z j from ite_eq_right k,(f j).resolve_left k]
    ring
  have h : (∑ j, (z j : ℚ)) = 3 := by exact_mod_cast n
  rw [Finset.sum_congr rfl (fun j _ => e j),Finset.sum_add_distrib,h,←Finset.sum_mul,
    ←Int.cast_sum] at t
  exact no_integer a (∑ j, b j) (by exact_mod_cast t.symm)

omit [Fintype J] in
theorem signed_middle (d : Signed h) (e : 3 < borderSize G U) :
    ∃ u, Admissible h u ∧ cut (net h) u U ≠ 1 ∧
      cut (net h) u U ≠ (borderSize G U : ℚ) := by
  obtain ⟨K,fi,z,A,t,g,p⟩ := d
  by_contra n
  apply signed_gap e t (signed_cut p h U)
  intro k
  by_cases b : cut (net h) (A k) U = 1
  · exact Or.inl b
  exact Or.inr (by by_contra q;exact n ⟨_,g k,b,q⟩)

end Marginal

end Xinghan.Plane
