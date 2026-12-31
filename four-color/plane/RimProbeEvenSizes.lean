import RimProbeEvenWallRows

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable {z : V → Bool} {e j : V × V}

variable [Fintype V]

/-- The two complementary cuts exactly partition the chosen maximum cut. -/
lemma fixedRows.complement (q : z ∈ fixedRows E x) :
    cutWall E (shadeMix z x) = cutWall E x \ cutWall E z := by
  ext i
  rw [Finset.mem_sdiff,cutWall.mem,cutWall.mem,cutWall.mem]
  by_cases h : i ∈ E
  · have k : z i.1 ≠ z i.2 → x i.1 ≠ x i.2 :=
      fun t => (cutWall.mem.mp ((fixedRows.wall _ _ _).mp q (cutWall.mem.mpr ⟨h,t⟩))).2
    simp only [h,true_and,shadeMix]
    revert k
    generalize x i.1 = a
    generalize x i.2 = b
    generalize z i.1 = c
    generalize z i.2 = d
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  simp [h]

lemma fixedRows.paired (q : z ∈ fixedRows E x) :
    shadeMix z x ∈ fixedRows E x := by
  rw [fixedRows.wall,fixedRows.complement q]
  exact Finset.sdiff_subset

lemma fixedRows.size (h : maximalBits E t x) (q : z ∈ fixedRows E x) :
    shadeCount E (shadeMix z x) + shadeCount E z = 2*t := by
  change (cutWall E (shadeMix z x)).card + (cutWall E z).card = _
  rw [fixedRows.complement q,Finset.card_sdiff_add_card_eq_card ((fixedRows.wall _ _ _).mp q)]
  exact h

end Frontier

end Xinghan.Plane
