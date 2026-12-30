import RimProbeArmTiles

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K I : Type} [CommRing K] [IsDomain K]
variable {s : I → I}

lemma huePower.pole (b : Hue ≃ K) (h : K) (d : ℕ) (small : d ≤ 2) :
    (∑ i, b i ^ 3 * (b i + h)^d) = h^d := by
  have := huePower.char b
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl
  · simp only [pow_zero,mul_one]
    exact huePower.three b
  · have g (i : Hue) : b i ^ 3 * (b i + h)^1 = b i ^ 4 + b i ^ 3 * h := by ring
    simp only [g,Finset.sum_add_distrib,←Finset.sum_mul]
    change huePower b 4 + huePower b 3 * h = _
    rw [huePower.silent4,huePower.three,one_mul,zero_add,pow_one]
  have g (i : Hue) : b i ^ 3 * (b i + h)^2 = b i ^ 5 + b i ^ 3 * h^2 := by grind
  simp only [g,Finset.sum_add_distrib,←Finset.sum_mul]
  change huePower b 5 + huePower b 3 * h^2 = _
  rw [huePower.silent5,huePower.three,one_mul,zero_add]

theorem huePower.dual (b : Hue ≃ K) (k d : ℕ) (small : d ≤ 2) :
    (∑ i, ∑ j, b i ^ 3 * b j ^ d * (b i + b j)^k) = huePower b (k+d) := by
  trans ∑ i, ∑ j, b i ^ 3 * (b i + b j)^d * b j ^ k
  · apply Finset.sum_congr rfl
    intro i _
    have t := huePower.translate b (b i) (fun h => b i ^ 3 * h ^ d * (b i+h)^k)
    rw [←t]
    simp only [←add_assoc,huePower.plus b,zero_add]
  rw [Finset.sum_comm]
  unfold huePower
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.sum_mul,huePower.pole b (b j) d small,pow_add,mul_comm]
end Frontier

end Xinghan.Plane
