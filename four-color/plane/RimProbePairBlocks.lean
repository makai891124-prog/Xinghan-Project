import RimProbePairDisk

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {x y : V} {S : Finset V}
variable {p q : Fin 6 → V} {f : V → Hue}

variable [Fintype V]

theorem PairOnSix.no_read (h : PairOnSix R S x p q)
    (v : Kempe.Proper (omitAt R x) f) (t : f ∘ p = laceCode) : False := by
  let u := sevenAround p q
  have d (i) : u i ≠ x := fun e => h.far i (in_three.mpr (.inl e))
  have m (i) : p i ≠ x := (h.graph.simple.diff _ _ (h.fan.spoke _)).symm
  have r (i j) (e : R (p i) (u j)) : f (u j) ≠ f (p i) := (v ⟨m i,d j,e⟩).symm
  have l (i) : f (u i) ≠ f (u (i+1)) := v ⟨d i,d _,h.links _⟩
  have a : f (p 4) = q2 := congrFun t 4
  have b : f (p 5) = q3 := congrFun t 5
  apply h.disc.no_lace (f:=f) (rim_rows.mpr (erase_three v))
    (congrFun t 3) (congrFun t 0) (congrFun t 1) (congrFun t 2)
    _ _ _ _ (l 1) (l 2) (l 0).symm (l 3)
  · rw [←a];exact r 4 2 (h.off 5).1.1
  · rw [←b];exact r 5 2 (h.off 5).1.2
  · rw [←a];exact r 4 1 (h.off 4).1.2
  rw [←b];exact r 5 3 (h.off 0).1.1

/-- A triangle with degrees 5,5,6 forces the absence of a prescribed
    alternating readout in the graph with just the six-valent vertex erased. -/
theorem FullFan.pair_blocks (h : FullFan R x p) (z : MaximalNet R S)
    (a : (friends R S (p 4)).card = 5) (b : (friends R S (p 5)).card = 5) :
    weightAt p (holes R x) laceCode = 0 := by
  obtain ⟨q,g⟩ := h.outer_ring (by decide) z
  have t : PairOnSix R S x p q := ⟨z,h,g,a,b⟩
  apply le_antisymm _ (six_nonnegative _ _ _)
  by_contra! l
  obtain ⟨f,m,k⟩ := six_pos.mp l
  exact t.no_read (rim_rows.mp m) k

end Frontier

end Xinghan.Plane
