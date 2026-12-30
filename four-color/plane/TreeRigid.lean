import TreeQuaternion

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

/-- An equality in the nonzero sector additionally fixes the root
    translation, and the sign accumulated along all internal vertices. -/
theorem rigid (h : deg T = deg U) (x : Field T) (p : alive x) (q : alive (transport h x)) :
    fringeL T x = fringeL U (transport h x) ∧ parity T x = parity U (transport h x) := by
  let y := transport h x
  let b := fringeL T x - fringeL U y
  have w : labels T x 0 = labels U y b :=
    (word_eq_iff h x y _ _).mpr ⟨by unfold b; abel,rfl⟩
  have d := congrArg product w
  rw [product_labels _ _ p,product_labels _ _ q] at d
  have t : (0 : Digit) = b := axis_inj (congrArg Prod.snd d)
  exact ⟨sub_eq_zero.mp t.symm,congrArg Prod.fst d⟩

theorem captured (h : deg T = deg U) (x : Field T) (p : alive x)
    (q : alive (transport h x)) (a : Digit) :
    labels T x a = labels U (transport h x) a :=
  (word_eq_iff h _ _ _ _).mpr ⟨congrArg (a + ·) (rigid h x p q).1,rfl⟩

theorem sign_sum {w : List Digit} {x : Field T} {y : Field U}
    (p : alive x) (q : alive y) (f : labels T x a = w) (g : labels U y b = w) :
    a = b ∧ parity T x = parity U y := by
  have e := congrArg product (f.trans g.symm)
  rw [product_labels _ _ p,product_labels _ _ q] at e
  exact ⟨axis_inj (congrArg Prod.snd e),congrArg Prod.fst e⟩

end Canopy

end Xinghan.Plane
