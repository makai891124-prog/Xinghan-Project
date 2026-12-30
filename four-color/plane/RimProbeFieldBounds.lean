import RimProbeFieldDegree

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Polynomial
variable {V K : Type} [CommRing K] [IsDomain K]
variable {i j k : Hue} {f g : V → Hue} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {a b c d : Polynomial K}


variable {I : Type} {F : I → Polynomial K} {D : Finset I} {n : ℕ}
variable {H : Hue → Polynomial K}

omit [IsDomain K] in
lemma hueMinor.bound (t : ∀ i, (H i).natDegree ≤ 1) (c : Hue) :
    (hueMinor H c).natDegree ≤ 3 := by
  let D := huePairs.filter (fun e => e.1 ≠ c ∧ e.2 ≠ c)
  have a (e) (_ : e ∈ D) : (hueDiff H e).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (t _) (t _))
  have b := poly_product_small a
  have r : D.card = 3 := hueMinor.size c
  unfold hueMinor
  refine natDegree_mul_le.trans ?_
  have g : natDegree (if c.2 then (-1:Polynomial K) else 1) = 0 := by split <;> simp
  rw [g,zero_add]
  exact b.trans r.le

omit [IsDomain K] in
lemma pinWeight.bound (t : ∀ i, (H i).natDegree ≤ 1) (m : V → ℕ) (v : V) (c : Hue) :
    (pinWeight m H v c).natDegree ≤ 3 + m v := by
  unfold pinWeight
  refine natDegree_mul_le.trans (Nat.add_le_add (hueMinor.bound t c) (natDegree_pow_le.trans ?_))
  exact (Nat.mul_le_mul_left _ (t c)).trans (by simp)

omit [IsDomain K] in
lemma edgeReading.bound (t : ∀ i, (H i).natDegree ≤ 1) (E : Finset (V × V)) (f : V → Hue) :
    (edgeReading E H f).natDegree ≤ E.card :=
  poly_product_small (fun _ _ => (natDegree_sub_le _ _).trans (max_le (t _) (t _)))

variable [Fintype V]

omit [IsDomain K] in
lemma colourMoment.bound (t : ∀ i, (H i).natDegree ≤ 1) (E : Finset (V × V))
    (A : Finset (V → Hue)) (m : V → ℕ) :
    (colourMoment E A m H).natDegree ≤ 3 * Fintype.card V + (∑ i, m i) + E.card := by
  unfold colourMoment weightedPanel
  apply poly_sum_bound
  intro f _
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (edgeReading.bound t E f))
  unfold siteWeight
  apply (poly_product_bound _ _).trans
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => pinWeight.bound t m v (f v))
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    mul_comm (Fintype.card V)] using b
end Frontier

end Xinghan.Plane
