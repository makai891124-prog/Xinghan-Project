import RimProbeFieldTips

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

variable {L J : List (V × V)} {d : ℕ}

def tipAdd (L : List (V × V)) (m : V → ℕ) (p : Fin 5 → V) (i j : Fin 5) :=
  tipCount L (moreDots (moreDots m (p i)) (p j))

def tipPairs (L : List (V × V)) (m : V → ℕ) (p : Fin 5 → V) :=
  let t := tipAdd L m p
  t 0 1 + t 0 2 + t 1 2 + t 0 3 + t 1 3 + t 2 3 + t 0 4 + t 1 4 + t 2 4 + t 3 4

theorem openSignal.tips (l : L.Nodup) (m : V → ℕ) (b : Hue ≃ K) (p : Fin 5 → V) :
    openSignal L.toFinset (legalPanel L.toFinset) m b p =
      (tipPairs L m p : K) := by
  rw [openSignal.decompose]
  simp only [tenTerms,fieldMoment.count l,tipPairs,tipAdd,Nat.cast_add]

theorem openSignal.parity (E : Finset (V × V)) (m : V → ℕ) (b : Hue ≃ K) (p : Fin 5 → V) :
    openSignal E (legalPanel E) m b p ≠ 0 ↔ tipPairs E.toList m p % 2 = 1 := by
  have t := openSignal.tips E.nodup_toList m b p
  rw [Finset.toList_toFinset] at t
  rw [t,huePower.odd b]
end Frontier

end Xinghan.Plane
