import TreeTape

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

lemma tape_add (T : Shape) (x y : Field T) :
    tape T (x+y) = List.zipWith (· + ·) (tape T x) (tape T y) := by
  induction T with
  | leaf => rfl
  | fork l r il ir =>
    have a : lhs (x+y) = lhs x + lhs y := rfl
    have b : rhs (x+y) = rhs x + rhs y := rfl
    have h := (tape_length l (lhs x)).trans (tape_length l (lhs y)).symm
    rw [tape,tape,tape,a,b,il,ir,List.zipWith_append h]
    rfl

def shuffle (h : deg T = deg U) : Field T ≃+ Field U where
  toFun := reorder h
  invFun := reorder h.symm
  left_inv := by
    intro x
    apply tape_inj
    rw [reorder_eq,reorder_eq]
  right_inv := by
    intro x
    apply tape_inj
    rw [reorder_eq,reorder_eq]
  map_add' := by
    intro x y
    apply tape_inj
    rw [reorder_eq,tape_add,tape_add,reorder_eq,reorder_eq]

/-- The group is elementary abelian of exponent three. An additive
    change of chart is automatically linear over the prime field. -/
def transport (h : deg T = deg U) : Field T ≃+ Field U :=
  ((asGroup T).trans (shuffle h)).trans (asGroup U).symm

def steps (T : Shape) (x : Field T) := tape T (gap T x)

theorem transport_iff (h : deg T = deg U) (x : Field T) (y : Field U) :
    transport h x = y ↔ steps T x = steps U y := by
  change undo U (reorder h (gap T x)) = y ↔ tape T (gap T x) = tape U (gap U y)
  constructor
  · rintro rfl
    rw [gap_undo,reorder_eq]
  · intro s
    have u : reorder h (gap T x) = gap U y := tape_inj U ((reorder_eq h _).trans s)
    rw [u,undo_gap]

theorem transport_comp {W : Shape} (h : deg T = deg U) (g : deg U = deg W) (x : Field T) :
    transport g (transport h x) = transport (h.trans g) x :=
  (transport_iff g _ _).mpr (((transport_iff h _ _).mp rfl).symm.trans
    ((transport_iff (h.trans g) _ _).mp rfl))

end Canopy

end Xinghan.Plane
