import RimProbeFieldDetect

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K] [IsDomain K]
variable {i j k : Hue} {f g : V → Hue} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {m : V → ℕ}

variable [Fintype V] {p : Fin 5 → V} {Q : (V → Hue) → K}
variable {T : Finset Hue} {v u : V} {M : ℕ}


def doorWeight (E : Finset (V × V)) (z : Hue → K) (p : Fin 5 → V) (f : V → Hue) :=
  edgeReading E z f * fivePairs (z ∘ f ∘ p)

def canClose (p : Fin 5 → V) (f : V → Hue) : Prop :=
  ∃ i, rimAvoids (f ∘ p) i

def closable (A : Finset (V → Hue)) (p : Fin 5 → V) :=
  A.filter (canClose p)

omit [Fintype V] in
theorem doorWeight.good (b : Hue ≃ K) (v : edgeLegal E f) (w : rimCycleOK (f ∘ p)) :
    doorWeight E b p f ≠ 0 ↔ canClose p f := by
  have e := edgeReading.good b.injective v
  unfold doorWeight canClose
  rw [mul_ne_zero_iff]
  exact and_iff_right e |>.trans (w.opens b)

omit [IsDomain K] in
lemma doorWeight.total (A : Finset (V → Hue)) (E : Finset (V × V)) (z : Hue → K)
    (p : Fin 5 → V) (m : V → ℕ) :
    sampleSum A (doorWeight E z p) z m = openSignal E A m z p := by
  simp only [sampleSum,doorWeight,openSignal,mul_assoc]

theorem SwapFamily.signal_iff (h : SwapFamily E A) (b : Hue ≃ K)
    (w : ∀ f ∈ A, rimCycleOK (f ∘ p)) :
    (∃ f ∈ A, canClose p f) ↔
      ∃ m, openSignal E A m b p ≠ 0 ∧ dotBudget (∑ v, m v) ≤ (closable A p).card ∧
        ∀ v, m v ≤ 3 := by
  have t (f) (u : f ∈ A) := doorWeight.good b (h.legal f u) (w f u)
  have s : liveTerms A (doorWeight E b p) = closable A p :=
    Finset.filter_congr t
  have r := sampleSum.witness b.injective A (doorWeight E b p)
  simp only [doorWeight.total,s] at r
  rw [←r]
  exact exists_congr fun f => and_congr_right fun u => (t f u).symm
end Frontier

end Xinghan.Plane
