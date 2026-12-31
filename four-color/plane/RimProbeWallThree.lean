import RimProbeWallOne

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable {z : V → Bool} {e j : V × V}

lemma uncovered.flip (E : Finset (V × V)) (x y z : V → Bool) :
    uncovered E x (shadeMix y z) = interiorCut E x z ↔ edgeLegal E (shadeHue x y) := by
  rw [←uncovered.none]
  simp only [Finset.ext_iff,uncovered.change,Finset.notMem_empty]
  exact forall_congr' fun i => by tauto

theorem cutRepair.odd_wall [Fintype V] (h : cutBound E t) (d : E.card = 3*t)
    (s : interiorCut E x z = {e}) (l : Odd (cutWall E z).card) :
    topPair E t x e = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y k
  obtain ⟨m,f⟩ := topPair.mem.mp k
  have a : edgeLegal E (shadeHue x (shadeMix y z)) := by
    rw [←uncovered.flip _ _ _ z,shadeMix.double,f,s]
  exact (shadeSet.mem.mp m).not_twice ((h.triple d _ _).mp a).2.1 l

end Frontier

end Xinghan.Plane
