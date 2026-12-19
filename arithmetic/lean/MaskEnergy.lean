import RepresentationTheory

namespace Xinghan.MaskEnergy
open DASFoundations DASFoundations.BinaryPrecision DASFoundations.RepresentationTheory
open DASFoundations.RepresentationTheory.BVec

variable {n : Nat}

theorem sum_nonneg (a : BVec n → Int) (ha : ∀ x, 0 ≤ a x) : 0 ≤ sumAll a := by
  induction n with
  | zero => exact ha .nil
  | succ n ih =>
    exact Int.add_nonneg (ih _ (fun x => ha (.cons .lo x))) (ih _ (fun x => ha (.cons .hi x)))

theorem zero_readout (a : BVec n → Int) : wht a (zero n) = sumAll a := by
  have h : ∀ x, a x * chi (zero n) x = a x := by
    intro x
    rw [chi_symm,chi_zero_right,Int.mul_one]
  simp only [wht,h]

theorem exact_gap (a m : BVec n → Int)
    (sq : ∀ x, m x * m x = m x) (support : ∀ x, a x * m x = a x) :
    let K := sumAll m
    let C := sumAll a
    sumAll (fun x => (K*a x-C*m x)*(K*a x-C*m x)) =
      K*(K*sumAll (fun x => a x*a x) - C*C) := by
  intro K C
  have e : ∀ x, (K*a x-C*m x)*(K*a x-C*m x) =
      K*K*(a x*a x)+(-2*K*C)*a x+C*C*m x := by
    intro x
    have g : (K*a x-C*m x)*(K*a x-C*m x) =
        K*K*(a x*a x)+(-2*K*C)*(a x*m x)+C*C*(m x*m x) := by grind
    rw [g,sq,support]
  simp only [e,sumAll_add,sumAll_const_mul]
  unfold K C
  grind

theorem paid_energy (a m : BVec n → Int)
    (sq : ∀ x, m x * m x = m x) (support : ∀ x, a x * m x = a x)
    (hp : 0 < sumAll m) :
    let K := sumAll m
    let C := wht a (zero n)
    (pow2Int n - K)*(C*C) ≤ K*(sumAll (fun x => wht a x*wht a x)-C*C) := by
  dsimp only
  rw [wht_parseval,zero_readout]
  have s := exact_gap a m sq support
  dsimp only at s
  have nn : ∀ z : Int, 0 ≤ z*z := by
    intro z
    by_cases h : 0 ≤ z
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -z := by omega
      have hz : -z * -z = z*z := by grind
      rw [← hz]; exact Int.mul_nonneg h' h'
  have g := sum_nonneg _ (fun x => nn (sumAll m*a x-sumAll a*m x))
  rw [s] at g
  have t : 0 ≤ sumAll m*sumAll (fun x => a x*a x) - sumAll a*sumAll a := by
    apply Int.le_of_not_gt
    intro h
    exact (Int.not_lt_of_ge g) (Int.mul_neg_of_pos_of_neg hp h)
  have e := Int.mul_nonneg (Int.le_of_lt (pow2Int_pos n)) t
  grind

theorem mask_attains (m : BVec n → Int) (sq : ∀ x, m x*m x = m x) :
    sumAll (fun x => wht m x*wht m x) - wht m (zero n)*wht m (zero n) =
      sumAll m * (pow2Int n - sumAll m) := by
  rw [wht_parseval,zero_readout]
  simp only [sq]
  grind

end Xinghan.MaskEnergy


