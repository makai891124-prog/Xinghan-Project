import RimProbeBoxOpen

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I K : Type} [CommRing K]
variable {E : Finset (V × V)} {p : I → Fin 5 → V}
variable {b : Hue ≃ K}

variable [Fintype V] [Fintype I]

lemma markBand.card (m : V → ℕ) :
    (∑ v : Patched V I, markBand m v) = (∑ v, m v) + Fintype.card I := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  have l (i : I) : (∑ v, markBand m (.inr (i,v))) = 1 := by
    change (∑ v, centerDots 1 v) = _
    rw [Fintype.sum_option]
    simp [centerDots]
  simp only [l,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
  rfl

theorem bandGraph.high (t : gateApart p) (h : willFit E p)
    (c : (legalPanel E).Nonempty) (d : E.card + 6 + 2 * Fintype.card I = 3 * Fintype.card V) :
    (bandGraph E p).card + 6 = 3 * Fintype.card (Patched V I) ∧
    (∃ m j, tipCount (bandGraph E p).toList m % 2 = 1 ∧ (∑ v, m v) = 6 + 3 * j ∧
      Fintype.card I ≤ (∑ v, m v) ∧ 16 * 4^j ≤ (legalPanel (bandGraph E p)).card ∧
      ∀ v, m v ≤ 3) := by
  have e : (bandGraph E p).card + 6 = 3 * Fintype.card (Patched V I) := by
    rw [bandGraph.card t,Patched.card]
    omega
  obtain ⟨m,j,k,a,u,v⟩ := (tipCount.test TwoBits.naming e).mp ((bandGraph.lifts t h).mpr c)
  have b := bandGraph.floor t k
  exact ⟨e,m,j,k,a,by omega,u,v⟩
end Frontier

end Xinghan.Plane
