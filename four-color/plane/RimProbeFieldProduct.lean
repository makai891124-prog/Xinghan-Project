import RimProbeFieldPower

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K] [IsDomain K]
variable {i j k : Hue} {f g : V → Hue} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {m : V → ℕ}

variable {b : Hue ≃ K} {a : K}


def fivePairs (y : Fin 5 → K) :=
  y 0 * y 1 + y 0 * y 2 + y 1 * y 2 + y 0 * y 3 +
    y 1 * y 3 + y 2 * y 3 + y 0 * y 4 + y 1 * y 4 + y 2 * y 4 + y 3 * y 4

def fiveAvoid (y : Fin 5 → K) (x : K) :=
  (x - y 0)*(x - y 1)*(x - y 2)*(x - y 3)*(x - y 4)

omit [IsDomain K] in
lemma fiveAvoid.expand (y : Fin 5 → K) :
    ∃ A B C D : K, ∀ x : K, fiveAvoid y x =
      x^5 + A*x^4 + fivePairs y*x^3 + B*x^2 + C*x^1 + D*x^0 := by
  refine ⟨-(y 0 + y 1 + y 2 + y 3 + y 4),
    -(y 0 * y 1 * y 2 + y 0 * y 1 * y 3 + y 0 * y 2 * y 3 + y 1 * y 2 * y 3 + y 0 * y 1 * y 4 + y 0 * y 2 * y 4 + y 1 * y 2 * y 4 +
      y 0 * y 3 * y 4 + y 1 * y 3 * y 4 + y 2 * y 3 * y 4),
    y 0 * y 1 * y 2 * y 3 + y 0 * y 1 * y 2 * y 4 + y 0 * y 1 * y 3 * y 4 + y 0 * y 2 * y 3 * y 4 +
      y 1 * y 2 * y 3 * y 4,
    -(y 0 * y 1 * y 2 * y 3 * y 4),?_⟩
  intro x
  unfold fiveAvoid fivePairs
  ring

theorem fiveAvoid.sum (b : Hue ≃ K) (y : Fin 5 → K) :
    (∑ i, fiveAvoid y (b i)) = fivePairs y := by
  obtain ⟨A,B,C,D,h⟩ := fiveAvoid.expand y
  simp only [h,Finset.sum_add_distrib,←Finset.mul_sum]
  change huePower b 5 + A*huePower b 4 + fivePairs y*huePower b 3 + B*huePower b 2 +
    C*huePower b 1 + D*huePower b 0 = _
  rw [huePower.silent5,huePower.silent4,huePower.three,huePower.silent _ 2 (by decide),
    huePower.silent _ 1 (by decide),huePower.silent _ 0 (by decide)]
  simp
end Frontier

end Xinghan.Plane
