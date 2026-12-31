import RimProbeCutGoal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

def dotMate (d : ℕ) : ℕ := if d = 1 then 2 else if d = 2 then 1 else d

lemma dotMate.power {K : Type} [CommRing K] [IsDomain K] (b : Hue ≃ K) (a : K)
    (d : ℕ) (k : d ≤ 3) : a ^ dotMate d = (a^d)^2 := by
  have s : (a^3)^2 = a^3 := by
    by_cases u : a = 0
    · simp [u]
    rw [huePower.cube b u,one_pow]
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl | rfl
  · simp [dotMate]
  · simp [dotMate]
  · have t := huePower.frobenius b a
    rw [←pow_mul]
    change a^1 = a^4
    rw [t,pow_one]
  exact s.symm

lemma dotMate.square {L K : Type} [CommRing K] [IsDomain K] (b : Hue ≃ K)
    (A : Finset L) (q : L → K) :
    (∑ i ∈ A, q i)^2 = ∑ i ∈ A, q i ^ 2 := by
  have := huePower.char b
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A u ih =>
    rw [Finset.sum_insert u,Finset.sum_insert u,←ih]
    grind

variable [Fintype V]

lemma spotReading.mate {K : Type} [CommRing K] [IsDomain K] (b : Hue ≃ K)
    (p : ∀ v, m v ≤ 3) (f : V → Hue) :
    spotReading (dotMate ∘ m) b f = (spotReading m b f)^2 := by
  unfold spotReading
  rw [←Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => dotMate.power b _ _ (p i)
end Frontier

end Xinghan.Plane
