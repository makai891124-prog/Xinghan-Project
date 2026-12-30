import RimProbeLoneFive

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {P Q : ℕ → Hue}

theorem SingleTrack.alternate (z : SingleTrack P Q) (n : ℕ) :
    bothHits (P n) (Q n) + bothHits (P (n+1)) (Q (n+1)) = 1 := by
  let w := fun i => bothHits (P (n+i)) (Q (n+i)) + bothHits (P (n+1+i)) (Q (n+1+i)) - 1
  have a (i) (_ : i ∈ Finset.range 10) : 0 ≤ w i := by
    unfold w
    rw [show n+1+i=n+i+1 by omega]
    exact sub_nonneg.mpr (z.vertical _).2
  have b := Finset.single_le_sum a (show 0 ∈ Finset.range 10 by decide)
  have c : (∑ i ∈ Finset.range 10, w i) = 0 := by
    simp only [w,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul]
    change slotCount P Q n 10 + slotCount P Q (n+1) 10 - _ = 0
    rw [z.five,z.five]
    decide
  rw [c] at b
  have t := a 0 (by decide)
  simp only [w,Nat.add_zero] at t b
  omega

theorem SingleTrack.shares (z : SingleTrack P Q) (n : ℕ) :
    (P (n+2) = q2 ↔ Q n = q2) ∧ (Q (n+2) = q2 ↔ P n = q2) := by
  have l := two_skips _ _ _ (z.left n) (z.left (n+1))
  have r := two_skips _ _ _ (z.right n) (z.right (n+1))
  have s := z.alternate n
  have t := z.alternate (n+1)
  rw [show n+1+1=n+2 by rfl] at l r t
  unfold bothHits at s t
  have u (c : Hue) : 0 ≤ vTwo c := by
    unfold vTwo
    split <;> decide
  have k (c : Hue) : c = q2 ↔ vTwo c = 1 := by
    simp [vTwo]
  have m := u (Q (n+1))
  have m' := u (P (n+1))
  have l₀ := u (P n)
  have l₂ := u (P (n+2))
  have r₀ := u (Q n)
  have r₂ := u (Q (n+2))
  rw [k,k,k,k]
  omega

theorem SingleTrack.four (z : SingleTrack P Q) (n : ℕ) :
    P (n+4) = q2 ↔ P n = q2 :=
  (z.shares (n+2)).1.trans (z.shares n).2
end Frontier

end Xinghan.Plane
