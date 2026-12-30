import TreeRigid

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

lemma opposite : ∀ a b : Digit, a ≠ 0 → b ≠ 0 → a ≠ b → b = -a := by decide

lemma two_nonzero (p : a ≠ 0) (q : b ≠ 0) (v : a + b ≠ 0) : a = b := by
  by_contra k
  exact v (by rw [opposite a b p q k,add_neg_cancel])

lemma jam (p : a ≠ 0) (q : b ≠ 0) (h : a + b ≠ 0) (k : a - b ≠ 0) : False :=
  k (sub_eq_zero.mpr (two_nonzero p q h))

lemma thrice (a : Digit) : a+a+a = 0 := by rw [third_zero,neg_add_cancel]

/-- Four rows of a linear transition suffice to force a two-variable obstruction. -/
lemma compressed (A B C D E : Digit) (p : A ≠ 0) (q : B ≠ 0) (v : C ≠ 0)
    (u : D ≠ 0) (w : E ≠ 0)
    (f : E - B ≠ 0) (g : A+B-C+D ≠ 0) (h : -(B+C+D+E) ≠ 0) (k : A+C-D+E ≠ 0) :
    False := by
  have t : E = -B := opposite B E q w (fun e => f (sub_eq_zero.mpr e.symm))
  rw [t,show B+C+D+ -B = C+D by abel] at h
  have y := two_nonzero v u (fun e => h (by rw [e,neg_zero]))
  rw [y,sub_add_cancel] at g
  rw [y,add_sub_cancel_right,t,← sub_eq_add_neg] at k
  exact jam p q g k

lemma crossed_rows (A B C D E Q K M S : Digit)
    (f : Q+K+M = (A+B+C)+B)
    (g : K = (B+C)+(A+C+D))
    (h : K+M+S = -(A+C+D))
    (k : S = (A+C+D)+(D+E)) :
    Q = E-B ∧ K = A+B-C+D ∧ M = -(B+C+D+E) ∧ S = A+C-D+E := by
  have y : K = A+B-C+D := by
    rw [g,show B+C+(A+C+D) = A+B+(C+C)+D by abel,third_zero,sub_eq_add_neg]
  have z : S = A+C-D+E := by
    rw [k,show A+C+D+(D+E) = A+C+(D+D)+E by abel,third_zero,sub_eq_add_neg]
  have r : M = -(B+C+D+E) := by
    calc
      _ = K+M+S-K-S := by abel
      _ = -(B+C+D+E) - (A+A+A) := by rw [h,y,z]; abel
      _ = _ := by rw [thrice,sub_zero]
  refine ⟨?_,y,r,z⟩
  calc
    _ = Q+K+M-K-M := by abel
    _ = E-B + (B+B+B) + (C+C+C) := by rw [f,y,r]; abel
    _ = _ := by rw [thrice,thrice,add_zero,add_zero]

end Canopy

end Xinghan.Plane
