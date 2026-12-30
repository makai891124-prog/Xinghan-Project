import RimProbeFieldRow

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

theorem tipPairs.budget (u : tipPairs L m p ≠ 0) :
    ∃ j : ℕ, L.length + (∑ v, m v) + 2 = 3 * Fintype.card V + 3 * j := by
  have b : ∃ i j, tipAdd L m p i j ≠ 0 := by
    by_contra! t
    simp [tipPairs,t] at u
  obtain ⟨i,k,y⟩ := b
  obtain ⟨j,d⟩ := tipCount.budget y
  rw [moreDots.count,moreDots.count] at d
  exact ⟨j,by omega⟩

lemma dotBudget.layer (j : ℕ) : dotBudget (6 + 3 * j) = 16 * 4 ^ j := by
  unfold dotBudget
  rw [show (6 + 3 * j)/3 = 2+j by omega,show (6+3*j)%3 = 0 by omega,pow_add]
  simp

theorem tipPairs.layer (h : E.card + 8 = 3 * Fintype.card V)
    (t : tipPairs E.toList m p % 2 = 1) :
    ∃ j, (∑ v, m v) = 6 + 3 * j ∧ dotBudget (∑ v, m v) = 16 * 4 ^ j := by
  obtain ⟨j,d⟩ := tipPairs.budget (L:=E.toList) (p:=p) (m:=m) (by omega)
  rw [Finset.length_toList] at d
  have l : (∑ v, m v) = 6 + 3 * j := by omega
  exact ⟨j,l,l.symm ▸ (dotBudget.layer j)⟩
end Frontier

end Xinghan.Plane
