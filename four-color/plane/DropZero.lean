import Passage

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Fin.CommRing
variable {D : Type} {G : Hypermap D}


def downStep (i : Fifth) (choose stay : Bool) : Fifth :=
  if i = 0 then (if choose then 4 else 0) else
    if stay then i else if i = 1 then 4 else i-1

lemma reaches_zero : ∀ (i : Fifth) (a b : Bool),
    downStep i a b = 0 ↔ i = 0 ∧ a = false := by
  unfold downStep;decide

set_option maxHeartbeats 800000 in
lemma one_side : ∀ (i j : Fifth) (a b r s : Bool), i ≠ j →
    (i = 0 → a = true → j = 1 → s = true) →
    (i = 0 → a = true → j = 4 → s = false) →
    (j = 0 → b = true → i = 1 → r = true) →
    (j = 0 → b = true → i = 4 → r = false) →
    (tight i j → r = true → s = true) →
    (tight j i → s = true → r = true) →
    downStep i a r ≠ downStep j b s := by
  have zh : ∀ (j : Fifth) (a b : Bool), j ≠ 0 →
      (a = true → j = 1 → b = true) → (a = true → j = 4 → b = false) →
      downStep 0 a false ≠ downStep j false b := by unfold downStep;decide
  have nn : ∀ (i j : Fifth) (r s : Bool), i ≠ 0 → j ≠ 0 → i ≠ j →
      (tight i j → r = true → s = true) → (tight j i → s = true → r = true) →
      downStep i false r ≠ downStep j false s := by unfold tight downStep;decide
  have nz (i : Fifth) (a r : Bool) (hi : i ≠ 0) : downStep i a r = downStep i false r := by
    simp only [downStep,hi,ite_false]
  have z (a r : Bool) : downStep 0 a r = downStep 0 a false := by simp [downStep]
  intro i j a b r s e ha hb hc hd hr hs
  by_cases hi : i = 0
  · subst i
    rw [z a r,nz j b s e.symm]
    exact zh j a s e.symm (ha rfl) (hb rfl)
  by_cases hj : j = 0
  · subst j
    rw [z b s,nz i a r e]
    exact (zh i b r e (hc rfl) (hd rfl)).symm
  rw [nz i a r hi,nz j b s hj]
  exact nn i j r s hi hj e hr hs

open Classical

def shiftZero (G : Hypermap D) (c : D → Fifth) (U : D → Prop) (x : D) : Fifth :=
  downStep (c x) (decide (U x)) (decide (IntoSet G c U x))

variable {c : D → Fifth} {U : D → Prop}

theorem zeros_after (G : Hypermap D) (c : D → Fifth) (U : D → Prop) (x : D) :
    shiftZero G c U x = 0 ↔ c x = 0 ∧ ¬U x := by
  rw [shiftZero,reaches_zero,decide_eq_false_iff_not]

/-- Remove any collection of zero labels with no tight passage between
    them (including self-passages), preserving every other zero. -/
theorem discharge_zero [Finite D] (h : G.Plain) (hc : Five G c)
    (hf : ∀ x, U (G.face x) ↔ U x)
    (ban : ∀ x y, U x → U y → ¬Passage G c x y) : Five G (shiftZero G c U) := by
  have atFirst (x : D) (a : c x = 0) (b : decide (U x) = true) (e : c (G.edge x) = 1) :
      decide (IntoSet G c U (G.edge x)) = true :=
    decide_eq_true (at_one (of_decide_eq_true b) a e)
  have atLast (x : D) (a : c x = 0) (b : decide (U x) = true) (e : c (G.edge x) = 4) :
      decide (IntoSet G c U (G.edge x)) = false :=
    decide_eq_false (not_at_four ban (of_decide_eq_true b) a e)
  have pass (x : D) (v : tight (c x) (c (G.edge x)))
      (e : decide (IntoSet G c U x) = true) :
      decide (IntoSet G c U (G.edge x)) = true :=
    decide_eq_true (into_step (of_decide_eq_true e) (.cross _ v))
  constructor
  · intro x
    have back := atFirst (G.edge x)
    have back' := atLast (G.edge x)
    have rev := pass (G.edge x)
    rw [G.plain_eq h] at back back' rev
    exact (one_side _ _ _ _ _ _ (hc.apart x).symm (atFirst x) (atLast x) back back' (pass x) rev).symm
  · intro x
    simp only [shiftZero,hc.same,hf,into_face]

end Xinghan.Plane
