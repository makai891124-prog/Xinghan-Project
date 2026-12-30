import RimProbeLoneFour

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {P Q : ℕ → Hue}

lemma SingleTrack.exchange (z : SingleTrack P Q) : SingleTrack Q P where
  left := z.right
  right := z.left
  turn := z.back
  back := z.turn
  step := fun i e => z.step i ⟨e.1.symm,e.2.symm⟩

lemma SingleTrack.sees_one (z : SingleTrack P Q) (n : ℕ) :
    (P n = q1 ↔ P (n+3) = q2) ∧ (Q n = q1 ↔ Q (n+3) = q2) := by
  have a := (z.right (n+9)).1
  have b := (z.left (n+9)).1
  rw [show n+9+1=n+10 by rfl,z.back] at a
  rw [show n+9+1=n+10 by rfl,z.turn] at b
  have l : P (n+9) = q2 ↔ Q (n+3) = q2 :=
    (z.four (n+5)).trans (z.shares (n+3)).1
  have r : Q (n+9) = q2 ↔ P (n+3) = q2 :=
    (z.exchange.four (n+5)).trans (z.shares (n+3)).2
  exact ⟨a.symm.trans r,b.symm.trans l⟩

def turnsDown (d e : Hue) : Prop :=
  (d = q0 ∧ e = q3) ∨ (d = q3 ∧ e = q2) ∨ (d = q2 ∧ e = q1) ∨ (d = q1 ∧ e = q0)

theorem SingleTrack.rotation (z : SingleTrack P Q) (n : ℕ) :
    turnsDown (P n) (P (n+1)) := by
  have w := z.alternate n
  unfold bothHits at w
  have a := (z.shares n).1
  have b := (z.shares (n+1)).1
  have c := (z.sees_one n).1
  have d := z.left n
  have f := (z.left (n+1)).2
  have g : Q n = q2 ↔ P (n+1) = q3 := a.symm.trans f.symm
  have j : Q (n+1) = q2 ↔ P n = q1 := b.symm.trans c.symm
  unfold vTwo at w
  simp only [g,j] at w
  exact (by
    unfold turnsDown tonePair
    decide : ∀ i j : Hue, tonePair i j →
      (if i = q2 then (1 : ℤ) else 0) + (if j = q3 then 1 else 0) +
      ((if j = q2 then 1 else 0) + (if i = q1 then 1 else 0)) = 1 → turnsDown i j) _ _ d w
end Frontier

end Xinghan.Plane
