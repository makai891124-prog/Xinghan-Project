import TreeShape

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

@[simp] lemma pivot_put (p : Field l) (a : Digit) (q : Field r) : pivot (put p a q) = a := rfl
@[simp] lemma lhs_put (p : Field l) (a : Digit) (q : Field r) : lhs (put p a q) = p := rfl
@[simp] lemma rhs_put (p : Field l) (a : Digit) (q : Field r) : rhs (put p a q) = q := rfl

theorem undo_gap (T : Shape) (x : Field T) : undo T (gap T x) = x := by
  induction T with
  | leaf => rfl
  | fork l r il ir =>
    simp only [gap,undo,lhs_put,rhs_put,pivot_put,il,ir,cross]
    exact ext_field rfl (by rw [pivot_put]; abel) rfl

theorem gap_undo (T : Shape) (x : Field T) : gap T (undo T x) = x := by
  induction T with
  | leaf => rfl
  | fork l r il ir =>
    simp only [gap,undo,cross,lhs_put,rhs_put,pivot_put,il,ir]
    exact ext_field rfl (by rw [pivot_put]; abel) rfl

lemma fringe_add (T : Shape) (x y : Field T) :
    fringeL T (x+y) = fringeL T x + fringeL T y ∧
    fringeR T (x+y) = fringeR T x + fringeR T y := by
  induction T with
  | leaf => simp [fringeL,fringeR]
  | fork l r il ir =>
    have a : lhs (x+y) = lhs x + lhs y := rfl
    have b : rhs (x+y) = rhs x + rhs y := rfl
    have c : pivot (x+y) = pivot x + pivot y := rfl
    simp only [fringeL,fringeR,c,a,b,(il _ _).1,(ir _ _).2]
    constructor <;> abel

lemma cross_add (x y : Field (fork l r)) : cross (x+y) = cross x + cross y := by
  have a : lhs (x+y) = lhs x + lhs y := rfl
  have b : rhs (x+y) = rhs x + rhs y := rfl
  have c : pivot (x+y) = pivot x + pivot y := rfl
  simp only [cross,c,a,b,(fringe_add _ _ _).2,(fringe_add _ _ _).1]
  abel

theorem gap_add (T : Shape) (x y : Field T) : gap T (x+y) = gap T x + gap T y := by
  induction T with
  | leaf => rfl
  | fork l r il ir =>
    refine ext_field ?_ (cross_add x y) ?_
    · exact il (lhs x) (lhs y)
    · exact ir (rhs x) (rhs y)

def asGroup (T : Shape) : Field T ≃+ Field T where
  toFun := gap T
  invFun := undo T
  left_inv := undo_gap T
  right_inv := gap_undo T
  map_add' := gap_add T

end Canopy

end Xinghan.Plane
