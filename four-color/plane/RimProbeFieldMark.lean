import RimProbeFieldMinor

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K]
variable {i j k : Hue} {f g : V → Hue} {r : K} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {W : V → Hue → K} {p : (V → Hue) → K}


def pinWeight (m : V → ℕ) (z : Hue → K) (v : V) (c : Hue) :=
  hueMinor z c * z c ^ m v

lemma pinWeight.splits (m : V → ℕ) (e : (i,j) ∈ huePairs) (z : Hue → K) (v : V) :
    splitsAt (z i - z j) i j (pinWeight m z v) :=
  (hueMinor.splits e z).times (z:=fun c => z c ^ m v) (by
    have h (n : ℕ) : z i - z j ∣ z i ^ n - z j ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show z i^(n+1)-z j^(n+1) =
          (z i-z j)*z i^n + z j*(z i^n-z j^n) by ring]
        exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right ih _)
    exact h _)

variable [Fintype V]

def colourMoment (E : Finset (V × V)) (A : Finset (V → Hue)) (m : V → ℕ) (z : Hue → K) :=
  weightedPanel E A (pinWeight m z) z

theorem SwapFamily.pair_power (h : SwapFamily E A) (m : V → ℕ) (z : Hue → K)
    (e : Hue × Hue) (s : e ∈ huePairs) :
    (hueDiff z e) ^ Fintype.card V ∣ colourMoment E A m z :=
  h.divisible (huePairs.ne s) (dvd_refl _) (pinWeight.splits m s z)

def legalPanel (E : Finset (V × V)) := Finset.univ.filter (edgeLegal E)

theorem legalPanel.closed (E : Finset (V × V)) : SwapFamily E (legalPanel E) where
  legal _ h := (Finset.mem_filter.mp h).2
  refill _ _ _ u _ _ _ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,u⟩
end Frontier

end Xinghan.Plane
