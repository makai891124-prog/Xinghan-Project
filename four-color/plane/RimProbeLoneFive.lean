import RimProbeLonePair

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {P Q : ℕ → Hue}

def slotCount (P Q : ℕ → Hue) (n m : ℕ) :=
  ∑ i ∈ Finset.range m, bothHits (P (n+i)) (Q (n+i))

lemma SingleTrack.counts (z : SingleTrack P Q) (n m : ℕ) :
    (aheadSide (P n) (Q n) - aheadSide (P (n+m)) (Q (n+m)) - slotCount P Q n m) % 2 = 0 := by
  induction m with
  | zero => simp [slotCount]
  | succ m ih =>
    have u := (z.vertical (n+m)).1
    unfold slotCount at *
    rw [Finset.sum_range_succ,←Nat.add_assoc n m 1]
    omega

lemma SingleTrack.ten_shift (z : SingleTrack P Q) (n : ℕ) :
    slotCount P Q (n+1) 10 = slotCount P Q n 10 := by
  have w : slotCount P Q n 11 =
      bothHits (P n) (Q n) + slotCount P Q (n+1) 10 := by
    unfold slotCount
    rw [Finset.sum_range_succ',add_comm]
    simp only [Nat.add_zero]
    congr 1
  unfold slotCount at w ⊢
  rw [Finset.sum_range_succ,z.turn,z.back,
    show bothHits (Q n) (P n) = bothHits (P n) (Q n) by simp [bothHits,add_comm]] at w
  omega

theorem SingleTrack.five (z : SingleTrack P Q) (n : ℕ) :
    slotCount P Q n 10 = 5 := by
  have a := z.counts n 10
  rw [z.turn,z.back] at a
  have b := (verticalStep.leader _ _ (z.step n)).1
  have low : (∑ _i ∈ Finset.range 10, (1 : ℤ)) ≤ slotCount P Q n 10 +
      slotCount P Q (n+1) 10 := by
    unfold slotCount
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [show n+1+i=n+i+1 by omega]
    exact (z.vertical _).2
  have hi : slotCount P Q n 10 + slotCount P Q (n+1) 10 + slotCount P Q (n+1+1) 10 ≤
      ∑ _i ∈ Finset.range 10, (2 : ℤ) := by
    unfold slotCount
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [show n+1+i=n+i+1 by omega,show n+1+1+i=n+i+2 by omega]
    exact z.triple _
  simp only [z.ten_shift,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at low hi
  omega
end Frontier

end Xinghan.Plane
