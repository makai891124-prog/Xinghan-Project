import RimProbeArrowOcean

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {P Q : ℕ → Hue} {i n t : ℕ} {d e r s : Hue}

def verticalStep (d e : Hue) :=
  ¬ ((d = q2 ↔ e = q2) ∧ (d = q3 ↔ e = q3))

def aheadSide (d e : Hue) : ℤ :=
  if d = q2 ∨ (e ≠ q2 ∧ d = q3) then 1 else 0

def bothHits (d e : Hue) : ℤ := vTwo d + vTwo e

lemma verticalStep.leader : ∀ d e : Hue, verticalStep d e →
    aheadSide d e + aheadSide e d = 1 ∧ bothHits d e ≤ 1 ∧ 0 ≤ bothHits d e := by
  unfold verticalStep aheadSide bothHits vTwo
  decide

lemma verticalStep.pass : ∀ d e r s : Hue, verticalStep d e → verticalStep r s →
    tonePair d r → tonePair e s →
    (aheadSide d e - aheadSide r s - bothHits d e) % 2 = 0 ∧
    1 ≤ bothHits d e + bothHits r s := by
  intro d e r s u v l m
  have a := (verticalStep.leader _ _ u).2
  have b := (verticalStep.leader _ _ v).2
  have c : q1 ≠ q2 := by decide
  have t : q1 ≠ q3 := by decide
  unfold bothHits vTwo at *
  unfold aheadSide
  by_cases k : d = q2
  · have w := l.1.mp k
    subst r
    simp [k,c,t] at a ⊢
    split_ifs at * <;> omega
  by_cases i : e = q2
  · have w := m.1.mp i
    subst s
    have y : r = q2 ∨ r = q3 := by
      by_contra! z
      exact v (by simp [z.1,z.2,c,t])
    rcases y with y|y <;> simp [k,i,y,c,show q3 ≠ q2 by decide]
  have y : (d = q3 ∧ e ≠ q3) ∨ (e = q3 ∧ d ≠ q3) := by
    by_cases h : d = q3
    · exact .inl ⟨h,fun j => u (by simp [h,j])⟩
    exact .inr ⟨Classical.byContradiction fun j => u (by simp [k,i,h,j]),h⟩
  rcases y with y|y
  · simp [show q3 ≠ q2 by decide,i,y.1,l.2.mp y.1,mt m.2.mpr y.2]
  simp [k,i,y.2,m.2.mp y.1,mt l.2.mpr y.2]

lemma two_skips : ∀ d e r : Hue, tonePair d e → tonePair e r →
    vTwo d + vTwo e + vTwo r ≤ 1 := by
  intro d e r u v
  have a : q1 ≠ q2 := by decide
  have b : q1 ≠ q3 := by decide
  unfold vTwo
  by_cases i : d = q2
  · have y := u.1.mp i
    simp [i,y,a,mt v.2.mpr (y.symm ▸ b : e ≠ q3)]
  by_cases j : e = q2
  · simp [i,j,v.1.mp j,a]
  simp [i,j]
  split <;> decide

structure SingleTrack (P Q : ℕ → Hue) : Prop where
  left : ∀ i, tonePair (P i) (P (i+1))
  right : ∀ i, tonePair (Q i) (Q (i+1))
  turn : ∀ i, P (i+10) = Q i
  back : ∀ i, Q (i+10) = P i
  step : ∀ i, verticalStep (P i) (Q i)

lemma SingleTrack.vertical (z : SingleTrack P Q) (i : ℕ) :
    (aheadSide (P i) (Q i) - aheadSide (P (i+1)) (Q (i+1)) - bothHits (P i) (Q i)) % 2 = 0 ∧
    1 ≤ bothHits (P i) (Q i) + bothHits (P (i+1)) (Q (i+1)) :=
  verticalStep.pass _ _ _ _ (z.step _) (z.step _) (z.left _) (z.right _)

lemma SingleTrack.triple (z : SingleTrack P Q) (i : ℕ) :
    bothHits (P i) (Q i) + bothHits (P (i+1)) (Q (i+1)) +
      bothHits (P (i+2)) (Q (i+2)) ≤ 2 := by
  have l := two_skips _ _ _ (z.left i) (z.left (i+1))
  have r := two_skips _ _ _ (z.right i) (z.right (i+1))
  rw [show i+1+1=i+2 by rfl] at l r
  unfold bothHits
  omega
end Frontier

end Xinghan.Plane
