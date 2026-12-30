import RimProbeArmStep

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K] [IsDomain K]
variable {E : Finset (V × V)} {v : V} {m p : V → ℕ} {b : Hue ≃ K}

variable [Fintype V]

theorem shiftTotal.reduce (b : Hue ≃ K) (E : Finset (V × V)) (v : V)
    (m p : V → ℕ) (d : ℕ) (g : shiftTotal b E v m p d ≠ 0) :
    ∃ q, (∀ i, p i ≤ q i ∧ q i ≤ m i + p i) ∧
      (∑ i, q i) + 3 ≤ (∑ i, m i) + (∑ i, p i) + d ∧
      fieldMoment E (legalPanel E) (threeHere q v) b ≠ 0 := by
  generalize t : (∑ i, m i) = n
  induction n using Nat.strong_induction_on generalizing m p d with
  | h n ih =>
    by_cases u : (∑ i, m i) = 0
    · have y : m = fun _ => 0 := by
        funext i
        have r : m i ≤ ∑ j, m j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        exact Nat.eq_zero_of_le_zero (r.trans_eq u)
      subst m
      rw [shiftTotal.stop,huePower.hit] at g
      split at g
      next k =>
        have w : 3 ≤ d := by unfold tripleHit at k;omega
        rw [one_mul] at g
        exact ⟨p,fun i => by simp,by omega,g⟩
      exact (g (zero_mul _)).elim
    obtain ⟨a,x,rfl⟩ := moreDots.peel m u
    rw [moreDots.count] at t
    have h : (∑ i, a i) < n := by omega
    rw [shiftTotal.step] at g
    by_cases r : shiftTotal b E v a (moreDots p x) d = 0
    · rw [r,zero_add] at g
      obtain ⟨q,w,k,l⟩ := ih _ h a p (d+1) g rfl
      refine ⟨q,fun i => ⟨(w i).1,?_⟩,by omega,l⟩
      have := (w i).2
      unfold moreDots
      omega
    obtain ⟨q,w,k,l⟩ := ih _ h a (moreDots p x) d r rfl
    rw [moreDots.count] at k
    refine ⟨q,?_,by omega,l⟩
    intro i
    have u := w i
    unfold moreDots at *
    omega
end Frontier

end Xinghan.Plane
