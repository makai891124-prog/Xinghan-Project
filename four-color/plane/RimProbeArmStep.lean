import RimProbeArmStart

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K] [IsDomain K]
variable {E : Finset (V × V)} {v : V} {m p : V → ℕ} {b : Hue ≃ K}

variable [Fintype V]

omit [IsDomain K] in
theorem shiftTotal.stop (b : Hue ≃ K) (E : Finset (V × V)) (v : V) (p : V → ℕ) (d : ℕ) :
    shiftTotal b E v (fun _ => 0) p d =
    huePower b d * fieldMoment E (legalPanel E) (threeHere p v) b := by
  unfold shiftTotal huePower
  rw [fieldMoment.every,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  simp [spotReading,mul_assoc]

omit [IsDomain K] in
theorem shiftTotal.step (b : Hue ≃ K) (E : Finset (V × V)) (v : V)
    (m p : V → ℕ) (d : ℕ) (u : V) :
    shiftTotal b E v (moreDots m u) p d =
    shiftTotal b E v m (moreDots p u) d + shiftTotal b E v m p (d+1) := by
  unfold shiftTotal
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  simp only [threeHere.spots,spotReading.add,pow_succ (b c) d]
  ring

lemma moreDots.peel (p : V → ℕ) (h : (∑ i, p i) ≠ 0) :
    ∃ m v, p = moreDots m v := by
  obtain ⟨v,g⟩ : ∃ i, p i ≠ 0 := by
    by_contra! e
    exact h (Finset.sum_eq_zero fun i _ => e i)
  refine ⟨fun i => p i - if i = v then 1 else 0,v,?_⟩
  funext i
  simp only [moreDots]
  split
  next e => subst i;omega
  simp
end Frontier

end Xinghan.Plane
