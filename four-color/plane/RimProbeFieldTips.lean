import RimProbeFieldEmpty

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

def tipCount : List (V × V) → (V → ℕ) → ℕ
  | [], m => if ∀ v, tripleHit (m v) then 1 else 0
  | a :: l, m => tipCount l (moreDots m a.1) + tipCount l (moreDots m a.2)

theorem fieldMoment.count (l : L.Nodup) (m : V → ℕ) (b : Hue ≃ K) :
    fieldMoment L.toFinset (legalPanel L.toFinset) m b = (tipCount L m : K) := by
  induction L generalizing m with
  | nil =>
    rw [List.toFinset_nil,fieldMoment.nil,tipCount]
    split <;> simp
  | cons a t ih =>
    obtain ⟨u,w⟩ := List.nodup_cons.mp l
    have d : a ∉ t.toFinset := by simpa using u
    rw [List.toFinset_cons,fieldMoment.insert d,ih w,ih w,tipCount,Nat.cast_add]

theorem fieldMoment.parity (E : Finset (V × V)) (m : V → ℕ) (b : Hue ≃ K) :
    fieldMoment E (legalPanel E) m b ≠ 0 ↔ tipCount E.toList m % 2 = 1 := by
  have t := fieldMoment.count E.nodup_toList m b
  rw [Finset.toList_toFinset] at t
  rw [t,huePower.odd b]
end Frontier

end Xinghan.Plane
