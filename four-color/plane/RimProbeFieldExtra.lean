import RimProbeFieldGate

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


variable [Fintype V]

def moreDots (m : V → ℕ) (a : V) (i : V) := m i + if i = a then 1 else 0

lemma moreDots.count (m : V → ℕ) (a : V) :
    (∑ v, moreDots m a v) = (∑ v, m v) + 1 := by
  simp [moreDots,Finset.sum_add_distrib]

omit [IsDomain K] in
lemma spotReading.add (m : V → ℕ) (a : V) (z : Hue → K) (f : V → Hue) :
    spotReading (moreDots m a) z f = spotReading m z f * z (f a) := by
  simp only [spotReading,moreDots,pow_add,Finset.prod_mul_distrib]
  have l (v) : z (f v) ^ (if v = a then 1 else (0:ℕ)) =
      if v = a then z (f v) else 1 := by split <;> simp
  simp [l]

omit [IsDomain K] in
lemma fieldMoment.add_two (E : Finset (V × V)) (A : Finset (V → Hue))
    (m : V → ℕ) (u v : V) (z : Hue → K) :
    fieldMoment E A (moreDots (moreDots m u) v) z =
    ∑ f ∈ A, (spotReading m z f * edgeReading E z f) * (z (f u) * z (f v)) := by
  unfold fieldMoment
  apply Finset.sum_congr rfl
  intro f _
  rw [spotReading.add,spotReading.add]
  ring
end Frontier

end Xinghan.Plane
