import RimProbeCutThird

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable [Fintype V] {A B C : Finset (V → Bool)}

theorem posShade.no_edge (h : cutBound E t) (u : E.card = 3*t)
    {e : V × V} (k : e ∈ E) :
    cubeTotal (posShade (shadeSet E t) (shadeKey e)) = 0 := by
  let A := posShade (shadeSet E t) (shadeKey e)
  have r (x) (a : x ∈ A) : maximalBits E t x ∧ x e.1 = x e.2 := by
    obtain ⟨w,p⟩ := Finset.mem_filter.mp a
    refine ⟨shadeSet.mem.mp w,?_⟩
    rw [signRow.edge] at p
    by_contra g
    norm_num [g] at p
  have m : jointSize A A A = 0 := by
    rw [jointSize,Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y⟩ p
    obtain ⟨z,v⟩ := Finset.mem_filter.mp p
    obtain ⟨a,b⟩ := Finset.mem_product.mp z
    have d := (h.triple u x y).mpr ⟨(r x a).1,(r y b).1,(r _ v).1⟩
    exact d e k (Prod.ext (r _ a).2 (r _ b).2)
  change cubeTotal A = 0
  rw [cubeTotal.joint,m,Nat.cast_zero,zero_mul]

theorem markCube.forced (h : cutBound E t) (u : E.card = 3*t)
    {e : V × V} (k : e ∈ E) :
    3*markCube (shadeSet E t) (shadeKey e) = -cubeTotal (shadeSet E t) := by
  have d := posShade.cube (shadeSet E t) (shadeKey e)
  rw [posShade.no_edge h u k] at d
  omega
end Frontier

end Xinghan.Plane
