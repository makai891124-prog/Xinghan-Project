import MixNetwork

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D V I J : Type} {x y : D} {i j : V} {S T : Set V}
variable {w u v : D → ℚ} {M N : D → Bool} {a b c : ℚ}

variable {L : Network D V}
variable [Fintype D]


structure Ensemble (L : Network D V) (w : D → ℚ) (I : Type) [Fintype I]
    (p : I → ℚ) (A : I → D → ℚ) : Prop where
  nn : ∀ i, 0 ≤ p i
  norm : ∑ i, p i = 1
  valid : ∀ i, p i ≠ 0 → Integral L (A i)
  mean : ∀ x, ∑ i, p i * A i x = w x

def Mixed (L : Network D V) (w : D → ℚ) : Prop :=
  ∃ (I : Type) (fi : Fintype I) (p : I → ℚ) (A : I → D → ℚ), @Ensemble D V _ L w I fi p A

theorem Integral.mixed (m : Integral L w) : Mixed L w := by
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => w,fun _ => by exact zero_le_one,
    by simp,fun _ _ => m,?_⟩
  intro x
  simp

variable [Fintype I] {p : I → ℚ} {A : I → D → ℚ}

lemma Ensemble.pos (m : Ensemble L w I p A) {k : I} (a : p k ≠ 0) : 0 < p k :=
  lt_of_le_of_ne (m.nn _) (Ne.symm a)

lemma Ensemble.entry (m : Ensemble L w I p A) (i : I) (x : D) :
    0 ≤ p i * A i x := by
  by_cases d : p i = 0
  · rw [d,zero_mul]
  exact mul_nonneg (m.nn _) ((m.valid i d).nn x)

lemma Ensemble.uses (m : Ensemble L w I p A) {k : I} (a : p k ≠ 0) :
    Uses w (A k) := by
  intro x h
  have v := m.valid k a
  have t : 0 < A k x := lt_of_le_of_ne (v.nn x) (Ne.symm h)
  rw [←m.mean x]
  exact lt_of_lt_of_le (mul_pos (m.pos a) t)
    (Finset.single_le_sum (f:=fun i => p i * A i x) (fun i _ => m.entry i x) (Finset.mem_univ k))

theorem Ensemble.cut_mean (m : Ensemble L w I p A) (S : Set V) :
    ∑ i, p i * cut L (A i) S = cut L w S := by
  simp only [cut,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases d : L.out S x
  · simp only [d,ite_true,m.mean]
  simp [d]

end Marginal

end Xinghan.Plane
