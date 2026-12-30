import RimProbeLoneSpin

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Spin Kempe Xinghan.Ten
variable {P Q : ℕ → Hue} {i n t : ℕ} {d e r s : Hue}

lemma verticalStep.swap (k : verticalStep d e) : verticalStep e d :=
  fun j => k ⟨j.1.symm,j.2.symm⟩

lemma verticalStep.criterion (k : tonePair d r) : verticalStep d e ↔ ¬tonePair e r := by
  unfold verticalStep tonePair
  rw [←k.1,←k.2,show (e=q2 ↔ d=q2) = (d=q2 ↔ e=q2) from propext iff_comm,
    show (e=q3 ↔ d=q3) = (d=q3 ↔ e=q3) from propext iff_comm]

lemma verticalStep.loop (l : ∀ i, tonePair (P i) (P (i+1))) (a : ∀ i, P (i+10)=Q i)
    (b : ∀ i, Q (i+10)=P i) (c : ∀ i < 10, ¬tonePair (Q i) (P (i+1))) :
    SingleTrack P Q := by
  refine ⟨l,?_,a,b,?_⟩
  · intro i
    rw [←a,←a,show i+1+10=i+10+1 by omega]
    exact l _
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases s : i < 10
    · exact (verticalStep.criterion (l i)).mpr (c _ s)
    have y := (ih (i-10) (by omega)).swap
    rw [show i=i-10+10 by omega,a,b]
    exact y

def twoPhases (d e : Hue) : Prop :=
  (d = q0 ∧ e = q2) ∨ (d = q1 ∧ e = q3) ∨ (d = q2 ∧ e = q0) ∨ (d = q3 ∧ e = q1)

lemma turnsDown.half (a : turnsDown d e) (b : turnsDown e r) : twoPhases d r := by
  rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    revert b <;> revert r <;> unfold turnsDown twoPhases <;> decide

lemma twoPhases.round (a : twoPhases d e) (b : twoPhases e r) : r = d := by
  exact (by unfold twoPhases; decide : ∀ d e r : Hue, twoPhases d e → twoPhases e r → r=d) _ _ _ a b

theorem verticalStep.rotation_iff (l : ∀ i, tonePair (P i) (P (i+1))) (a : ∀ i, P (i+10)=Q i)
    (b : ∀ i, Q (i+10)=P i) :
    (∀ i < 10, ¬tonePair (Q i) (P (i+1))) ↔ ∀ i, turnsDown (P i) (P (i+1)) := by
  refine ⟨fun c => (verticalStep.loop l a b c).rotation,?_⟩
  intro c i _
  have m (j) : twoPhases (P j) (P (j+2)) := (c j).half (c (j+1))
  have f (j) : P (j+4) = P j := (m j).round (m (j+2))
  have v := m i
  apply (verticalStep.criterion (l i)).mp
  rw [←a,show i+10=i+6+4 by rfl,f,show i+6=i+2+4 by rfl,f]
  exact (by unfold twoPhases verticalStep; decide : ∀ d e : Hue,
    twoPhases d e → verticalStep d e) _ _ v
end Frontier

end Xinghan.Plane
