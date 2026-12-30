import RimProbeFieldExtra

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


variable [Fintype V] {p : Fin 5 → V}


def openSignal (E : Finset (V × V)) (A : Finset (V → Hue)) (m : V → ℕ)
    (z : Hue → K) (p : Fin 5 → V) :=
  ∑ f ∈ A, (spotReading m z f * edgeReading E z f) * fivePairs (z ∘ f ∘ p)

def tenTerms (t : Fin 5 → Fin 5 → K) :=
  t 0 1 + t 0 2 + t 1 2 + t 0 3 + t 1 3 + t 2 3 + t 0 4 + t 1 4 + t 2 4 + t 3 4

omit [IsDomain K] in
lemma openSignal.decompose (E : Finset (V × V)) (A : Finset (V → Hue)) (m : V → ℕ)
    (z : Hue → K) (p : Fin 5 → V) :
    openSignal E A m z p =
      tenTerms (fun i j => fieldMoment E A (moreDots (moreDots m (p i)) (p j)) z) := by
  simp only [openSignal,tenTerms,fieldMoment.add_two,fivePairs,Function.comp_apply,
    mul_add,Finset.sum_add_distrib]

theorem SwapFamily.small_signal (h : SwapFamily E A) (b : Hue ≃ K) (p : Fin 5 → V)
    (k : E.card + (∑ v, m v) + 2 < 3 * Fintype.card V) :
    openSignal E A m b p = 0 := by
  rw [openSignal.decompose]
  have w (i j) : fieldMoment E A (moreDots (moreDots m (p i)) (p j)) b = 0 := by
    apply h.field_vanish
    rw [moreDots.count,moreDots.count]
    omega
  simp [tenTerms,w]

theorem SwapFamily.five_silent (h : SwapFamily E A) (b : Hue ≃ K) (p : Fin 5 → V)
    (k : E.card + 8 = 3 * Fintype.card V) (w : (∑ v, m v) ≤ 5) : openSignal E A m b p = 0 :=
  h.small_signal b p (by omega)
end Frontier

end Xinghan.Plane
