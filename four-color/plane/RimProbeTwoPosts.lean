import RimProbeGapTrade

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {b : Bool} {w : I → Hue} {s : Bool → ℤ}
variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T : Tables V} {f : V → Hue}

variable [Fintype I] {Z : I → Prop} {g : V → Hue}

/-- The marked lane occurs at just these two positions. -/
def twoPosts (i j : I) (w : I → Hue) : Prop :=
  ∀ k, (w k).1 = true ↔ k = i ∨ k = j

lemma BlockOrbit.posts (z : BlockOrbit false P Surjective w)
    (t : twoPosts i j w) : P i j := by
  obtain ⟨a,b,r,h,k⟩ := (all_mixed z.same).mpr z.kept q2
  have u := (t a).mp (by rw [h];rfl)
  have v := (t b).mp (by rw [k];rfl)
  have m : a ≠ b := by
    intro e
    exact (by decide : q2 ≠ invert false q2) (h.symm.trans (e ▸ k))
  rcases u with rfl | rfl <;> rcases v with e | e
  · exact (m e.symm).elim
  · exact e ▸ r
  · rw [← e]
    exact z.disk.eqv.symm r
  exact (m e.symm).elim

def inSide (i j : I) (k : I) : Prop := i < k ∧ k < j

def farSide (i j : I) (k : I) : Prop := k < i ∨ j < k

lemma BlockOrbit.fenced (z : BlockOrbit false P Surjective w)
    (t : twoPosts i j w) (a : inSide i j k) (r : P k l) : inSide i j l := by
  have b : ¬P i k := by
    intro g
    have u : (w i).1 = (w k).1 := z.same g
    have v := (t k).mp (u.symm.trans ((t i).mpr (.inl rfl)))
    exact v.elim (ne_of_gt a.1) (ne_of_lt a.2)
  exact caught_inside z.disk a.1 a.2 (z.posts t) b r

theorem BlockOrbit.sides (z : BlockOrbit false P Surjective w)
    (t : twoPosts i j w) (ij : i < j) : whole P (inSide i j) ∧ whole P (farSide i j) := by
  refine ⟨fun _ _ r a => z.fenced t a r,?_⟩
  intro k l c a
  have u : ¬(k = i ∨ k = j) := by
    unfold farSide at a
    rintro (e|e) <;> rw [e] at a
    · exact a.elim (lt_irrefl _) (not_lt.mpr ij.le)
    exact a.elim (not_lt.mpr ij.le) (lt_irrefl _)
  have m : ¬(l = i ∨ l = j) := fun h =>
    u ((t k).mp ((show (w k).1 = (w l).1 from z.same c).trans ((t l).mpr h)))
  rcases lt_trichotomy l i with e|e|e
  · exact .inl e
  · exact (m (.inl e)).elim
  rcases lt_trichotomy l j with h|h|h
  · have v := z.fenced t (k := l) (l := k) ⟨e,h⟩ (z.disk.eqv.symm c)
    exact (a.elim (not_lt.mpr v.1.le) (not_lt.mpr v.2.le)).elim
  · exact (m (.inr h)).elim
  exact .inr h

end Frontier

end Xinghan.Plane
