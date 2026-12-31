import RimProbeWallTotal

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

theorem cutWall.exists_lone (h : cutBound E t) (d : E.card = 3*t) (k : (cutWall E z).card = 5) :
    (legalPanel E).Nonempty ↔
      ∃ x ∈ shadeSet E t, ∃ e ∈ cutWall E z, interiorCut E x z = {e} ∧
        cutRepair E x e ∧ topPair E t x e = ∅ := by
  rw [cutWall.detect h d k]
  constructor
  · rintro ⟨x,a⟩
    have l := loneSet.mem.mp a
    have m := shadeSet.mem.mpr (l.max h d)
    obtain ⟨e,s,r⟩ := l
    have t := interiorCut.mem.mp (show e ∈ interiorCut E x z by simp [s])
    have o : Odd (cutWall E z).card := by rw [k]; exact ⟨2,rfl⟩
    exact ⟨x,m,e,cutWall.mem.mpr ⟨t.1,t.2.2⟩,s,r,cutRepair.odd_wall h d s o⟩
  rintro ⟨x,_,e,_,a,w,_⟩
  exact ⟨x,loneSet.mem.mpr ⟨e,a,w⟩⟩

theorem cutWall.agree (h : cutBound E t) (d : E.card = 3*t)
    (p : (cutWall E x).card = 5) (q : (cutWall E z).card = 5) :
    (∑ r ∈ loneSet E x, (fixedRows E r).card) =
      ∑ r ∈ loneSet E z, (fixedRows E r).card := by
  have v := cutWall.sum h d p
  have w := cutWall.sum h d q
  omega

end Frontier

end Xinghan.Plane
