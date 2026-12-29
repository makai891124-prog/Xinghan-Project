import Projections

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {R I : Type} {p q r : I → Digit} {a b : Digit}


/-- On the four corner types use offsets x ± y ± z, in row order.
    The two axis types impose precisely y ≠ 0 and z ≠ 0. -/
def SquareExit (a b c d : Digit) : Prop :=
  ∃ x y z : Digit, y ≠ 0 ∧ z ≠ 0 ∧
    x+y+z+a ≠ 0 ∧ x+y-z+b ≠ 0 ∧ x-y+z+c ≠ 0 ∧ x-y-z+d ≠ 0

lemma avoid_two : ∀ a b : Digit, ∃ x, x+a ≠ 0 ∧ x+b ≠ 0 := by decide

lemma row_split : ∀ u v : Digit, u ≠ v →
    ∃ x y : Digit, y ≠ 0 ∧ x+y = u ∧ x-y = v := by decide

lemma row_equal : ∀ a b : Digit, a ≠ b →
    ∃ z : Digit, z ≠ 0 ∧ z+a = -z+b := by
  intro a b e
  exact ⟨a-b, sub_ne_zero.mpr e, (show ∀ a b : Digit, a-b+a = -(a-b)+b by decide) _ _⟩

theorem first_row {a b : Digit} (h : a ≠ b) (c d : Digit) : SquareExit a b c d := by
  obtain ⟨z,hz,e⟩ := row_equal a b h
  obtain ⟨v,hc,hd⟩ := avoid_two (z+c) (-z+d)
  obtain ⟨u,ha,hu⟩ := avoid_two (z+a) (-v)
  obtain ⟨x,y,hy,hx,hw⟩ := row_split u v (sub_ne_zero.mp (by rwa [sub_eq_add_neg]))
  refine ⟨x,y,z,hy,hz,?_⟩
  rw [hx,hw,sub_eq_add_neg u,sub_eq_add_neg v,add_assoc,add_assoc u,add_assoc v,add_assoc v,←e]
  exact ⟨ha,ha,hc,hd⟩

lemma SquareExit.swapRows {a b c d : Digit} (h : SquareExit a b c d) :
    SquareExit c d a b := by
  obtain ⟨x,y,z,hy,hz,h1,h2,h3,h4⟩ := h
  refine ⟨x,-y,z,neg_ne_zero.mpr hy,hz,?_⟩
  rw [←sub_eq_add_neg,sub_neg_eq_add]
  exact ⟨h3,h4,h1,h2⟩

lemma SquareExit.transpose {a b c d : Digit} (h : SquareExit a b c d) :
    SquareExit a c b d := by
  obtain ⟨x,y,z,hy,hz,h1,h2,h3,h4⟩ := h
  refine ⟨x,z,y,hz,hy,?_⟩
  simp only [sub_eq_add_neg] at *
  rw [add_right_comm x z y,add_right_comm x z (-y),add_right_comm x (-z) y,
    add_right_comm x (-z) (-y)]
  exact ⟨h1,h3,h2,h4⟩

/-- A nonconstant offset on the four corners always breaks the obstruction.
    Moving along a differing row makes its two forbidden values coincide.
    Then each row has at most two forbidden values and one has only one. -/
theorem square_exit (a b c d : Digit) (h : ¬ (a = b ∧ a = c ∧ a = d)) :
    SquareExit a b c d := by
  by_cases e : a = b
  · by_cases f : c = d
    · have ne : a ≠ c := fun g => h ⟨e,g,g.trans f⟩
      exact (first_row ne b d).transpose
    · exact (first_row f a b).swapRows
  · exact first_row e c d

end Xinghan.Plane
