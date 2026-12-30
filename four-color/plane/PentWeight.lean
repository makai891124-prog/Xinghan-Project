import Catalogue

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Shadow (Seat Ink)
open Shadow.Seat
variable {S : Finset V} {x : V}
open Shadow (Word atSeat)
variable {w : Word} {A : Reduction.Graph V} {y : Seat → V} {f : V → Boundary.Color}
variable [Fintype V]

omit [Fintype V] in
lemma common_pent (k : Fixed.Wheel A x y) : Shared A x (y q) (y p) (y r) :=
  ⟨k.spoke q,k.spoke p,k.spoke r,A.symm (k.ring p),k.ring q⟩

theorem uniform_edge (k : Fixed.Wheel A x y) (bad : ¬ Boundary.Colorable A.edge) :
    (everyRecord A x).card = 5 * edgeWeight A x (y q) (y p) (y r) := by
  have no : ¬ Reduction.DoubleUse A x := fun h => bad ((Reduction.double_iff k.rim rfl).mp h)
  obtain ⟨all,nd,total⟩ := Fixed.finite_states A x (catalogue V)
  have n := Fixed.count_diagonals k (catalogue_support A x) no nd total
  have eq : OrbitCount.fiber (Fixed.phase k) all 0 =
      all.filter (fun z => decide (flank A x (y q) (y p) (y r) z.val)) := by
    unfold OrbitCount.fiber
    congr 1
    funext z
    exact decide_eq_decide.mpr (marked_zero k no z).symm
  rw [catalogue_size nd total,eq,filtered_size nd total,← edge_rows] at n
  exact n

theorem peripheral (k : Fixed.Wheel A x y) (bad : ¬ Boundary.Colorable A.edge) :
    (everyRecord A x).card = 5 * edgeWeight A (y q) x (y p) (y r) := by
  rw [uniform_edge k bad,common_weight (common_pent k)]

end Xinghan.Plane
