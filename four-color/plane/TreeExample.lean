import TreeJam

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

/-- Ordered six-leaf bracketings. -/
def leftSix :=
  fork (fork (fork leaf (fork (fork leaf leaf) leaf)) leaf) leaf
def rightSix :=
  fork leaf (fork leaf (fork (fork leaf leaf) (fork leaf leaf)))

def wire (u v w x y z : Digit) : List Digit := [v,u,w,y,x,z]

lemma differences6 {u v w x y z : Digit} (T : Shape) (p : Field T) (r : Digit)
    (h : labels T p r = [u,v,w,x,y,z]) :
    steps T p = [v-u,w-v,x-w,y-x,z-y] := by
  rw [labels_eq] at h
  have e : plot u [v-u,w-v,x-w,y-x,z-y] = [u,v,w,x,y,z] := by
    simp only [plot,add_sub_cancel]
  exact (plot_inj _ _ _ _ (h.trans e.symm)).2

def valid5 (A B C D E : Digit) := A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ D ≠ 0 ∧ E ≠ 0

lemma first_five {u v w x y z : Digit} (ok : parses leftSix [u,v,w,x,y,z]) :
    ∃ A B C D E, valid5 A B C D E ∧
      v-u = A+B+C ∧ w-v = B ∧ x-w = B+C ∧ y-x = A+C+D ∧ z-y = D+E := by
  unfold leftSix at ok
  obtain ⟨h,k,r,e⟩ := ok
  have d := differences6 _ _ _ e
  let A := pivot (lhs (lhs h))
  let B := pivot (lhs (rhs (lhs (lhs h))))
  let C := pivot (rhs (lhs (lhs h)))
  let D := pivot (lhs h)
  let E := pivot h
  refine ⟨A,B,C,D,E,?_,?_⟩
  · simp only [alive_iff] at k
    exact ⟨k.1.1.2.1,k.1.1.2.2.1.2.1,k.1.1.2.2.2.1,k.1.2.1,k.2.1⟩
  · simp only [steps_fork,show ∀ u, steps leaf u = [] from fun _ => rfl,
      List.cons_append,List.nil_append,List.cons.injEq,cross,fringeR,fringeL,
      add_zero,zero_add,and_true] at d
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := d
    rw [←h₁,←h₂,←h₃,←h₄,←h₅]
    unfold A B C D E
    refine ⟨?_,?_,?_,?_,?_⟩ <;> abel

end Canopy

end Xinghan.Plane
