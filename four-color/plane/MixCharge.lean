import MixThirds

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D V I J : Type} {x y : D} {i j : V} {S T : Set V}
variable {w u v : D → ℚ} {M N : D → Bool} {a b c : ℚ}

variable {L : Network D V}
variable [Fintype D]


variable [Fintype I] {p : I → ℚ} {A : I → D → ℚ} {k : I}


def charge (L : Network D V) (u : D → ℚ) (S : Set V) (m : ℕ) : ℚ :=
  (cut L u S - 1) / ((m:ℚ) - 1)

lemma Ensemble.charge_mean (h : Ensemble L w I p A) (S : Set V) (m : ℕ) :
    ∑ i, p i * charge L (A i) S m = charge L w S m := by
  simp only [charge,div_eq_mul_inv,←mul_assoc,← Finset.sum_mul,mul_sub,mul_one,
    Finset.sum_sub_distrib,h.norm,h.cut_mean]

lemma Ensemble.below (h : Ensemble L w I p A) {f : I → ℚ}
    (e : (∑ i, p i * f i) < a) : ∃ i, p i ≠ 0 ∧ f i < a := by
  by_contra n
  apply e.not_ge
  calc
    a = ∑ i, p i * a := by rw [←Finset.sum_mul,h.norm,one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      by_cases k : p i = 0
      · simp [k]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt (fun l => n ⟨i,k,l⟩)) (h.nn _)

variable [Fintype V]

lemma charge_nn (g : Integral L u) (o : Odd S.ncard) {m : ℕ} (d : 1 ≤ m) :
    0 ≤ charge L u S m :=
  div_nonneg (sub_nonneg.mpr (g.feasible.lower S o))
    (sub_nonneg.mpr (by exact_mod_cast d))

theorem Ensemble.tight_on (h : Ensemble L w I p A) (e : p k ≠ 0)
    (o : Odd S.ncard) (t : cut L w S = 1) : cut L (A k) S = 1 := by
  have q (i : I) : 0 ≤ p i * (cut L (A i) S - 1) := by
    by_cases n : p i = 0
    · simp [n]
    exact mul_nonneg (h.nn i) (sub_nonneg.mpr ((h.valid i n).feasible.lower S o))
  have u : (∑ i, p i * (cut L (A i) S - 1)) = 0 := by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,h.norm,h.cut_mean,t,sub_self]
  have b := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => q i)).mp u k (Finset.mem_univ _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_left e)

end Marginal

end Xinghan.Plane
