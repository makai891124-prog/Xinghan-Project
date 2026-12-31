import RimProbeEvenSum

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

lemma fixedRows.wall (E : Finset (V × V)) (x z : V → Bool) :
    z ∈ fixedRows E x ↔ cutWall E z ⊆ cutWall E x := by
  rw [fixedRows.mem,Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h e u
    obtain ⟨r,s⟩ := cutWall.mem.mp u
    exact cutWall.mem.mpr ⟨r,fun a => h e (interiorCut.mem.mpr ⟨r,a,s⟩)⟩
  intro h i q
  obtain ⟨r,a,s⟩ := interiorCut.mem.mp q
  exact (cutWall.mem.mp (h (cutWall.mem.mpr ⟨r,s⟩))).2 a

def extendingCuts (E : Finset (V × V)) (t : ℕ) (z : V → Bool) :=
  (shadeSet E t).filter fun x => cutWall E z ⊆ cutWall E x

theorem evenTrace.flow (E : Finset (V × V)) (t : ℕ) :
    evenTrace E t = ∑ z, cutSign E z * (extendingCuts E t z).card := by
  have c (x : V → Bool) : switchSum E x =
      ∑ z, if cutWall E z ⊆ cutWall E x then cutSign E z else 0 := by
    have a : fixedRows E x =
        Finset.univ.filter fun z => cutWall E z ⊆ cutWall E x := by
      ext; simp [fixedRows.wall]
    rw [switchSum,a,Finset.sum_filter]
  simp only [evenTrace,c]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro z _
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  rfl

end Frontier

end Xinghan.Plane
