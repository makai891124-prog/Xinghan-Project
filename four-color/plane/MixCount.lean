import MixDecompose

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D V I J : Type} {x y : D} {i j : V} {S T : Set V}
variable {w u v : D → ℚ} {M N : D → Bool} {a b c : ℚ}

variable {L : Network D V}
variable [Fintype D]


def internal (L : Network D V) (u : D → ℚ) (S : Set V) (x : D) : ℕ :=
  if L.src x ∈ S ∧ L.dst x ∈ S ∧ u x = 1 ∧
      Fintype.equivFin D x < Fintype.equivFin D (L.rev x) then 1 else 0

lemma each_end (p : Integral L u) (S : Set V) (x : D) :
    (if L.dst x ∈ S then u x else 0) =
      (if L.out Sᶜ x then u x else 0) +
      ((internal L u S x : ℚ) + (internal L u S (L.rev x) : ℚ)) := by
  have a : L.out Sᶜ x ↔ L.src x ∉ S ∧ L.dst x ∈ S := by simp [Network.out]
  unfold internal
  rw [L.back,p.symm,L.undo]
  have rev : L.src (L.rev x) = L.dst x := rfl
  simp only [rev]
  rcases p.binary x with e|e
  · simp [e]
  have k : Fintype.equivFin D x ≠ Fintype.equivFin D (L.rev x) := by
    intro b
    have d := congrArg L.src ((Fintype.equivFin D).injective b)
    exact one_ne_zero (e.symm.trans (p.loop x d))
  rcases lt_or_gt_of_ne k with b|b <;>
    by_cases i : L.src x ∈ S <;> by_cases j : L.dst x ∈ S <;>
    simp [i,j,e,b,not_lt.mpr b.le,a]

variable [Fintype V]

theorem Integral.count (p : Integral L u) (S : Set V) :
    (S.ncard : ℚ) = cut L u S + 2 * (↑(∑ x, internal L u S x) : ℚ) := by
  rw [←inlet p.toUnitLoad S]
  simp only [each_end p S,Finset.sum_add_distrib]
  rw [rev_sum L (fun x => (internal L u S x : ℚ))]
  rw [←cut_compl p.toUnitLoad S,cut,Nat.cast_sum,two_mul]

theorem Integral.feasible (p : Integral L u) : Feasible L u := by
  refine ⟨p.toUnitLoad,?_⟩
  intro S o
  have k : 0 ≤ cut L u S := by
    apply Finset.sum_nonneg
    intro x _
    split
    · exact p.nn _
    exact le_rfl
  obtain ⟨j,e⟩ := o
  have b := p.count S
  have t : (2:ℚ)*(↑(∑ x, internal L u S x) : ℚ) ≤ S.ncard := by linarith only [k,b]
  have a : 2*(∑ x, internal L u S x) ≤ S.ncard := by exact_mod_cast t
  have h : 2*(∑ x, internal L u S x) + 1 ≤ S.ncard := by omega
  have g : (2:ℚ)*(↑(∑ x, internal L u S x) : ℚ) + 1 ≤ S.ncard := by exact_mod_cast h
  linarith only [g,b]

theorem mixed_iff (L : Network D V) (w : D → ℚ) (p : UnitLoad L w) :
    Mixed L w ↔ Feasible L w := by
  refine ⟨?_,decompose⟩
  rintro ⟨I,fi,q,A,m⟩
  refine ⟨p,?_⟩
  intro S o
  rw [←m.cut_mean S,←m.norm]
  apply Finset.sum_le_sum
  intro i _
  by_cases d : q i = 0
  · simp [d]
  exact le_mul_of_one_le_right (m.nn _) ((m.valid i d).feasible.lower S o)

end Marginal

end Xinghan.Plane
