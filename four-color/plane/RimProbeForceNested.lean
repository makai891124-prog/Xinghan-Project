import RimProbeNestedPairs
import RimProbeForceTriple

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


variable {s r : Fin 6} {t : Six}
variable {R L : V → V → Prop} {x v w y : V} {S K : Finset V} {f : V → Hue}

variable [Fintype V]

theorem FullFan.force_nested (h : FullFan R x u) (z : MaximalNet R S) :
    0 < weightAt u (holes R x) nestCode := by
  have a : bothNear R x (u 0) (u 1) := ⟨h.spoke _,h.next_six 0⟩
  have b : bothNear R x (u 0) (u 5) :=
    ⟨h.spoke _,z.simple.back _ _ (h.next_six 5)⟩
  have t (i : Fin 6) : u i ≠ x := (z.simple.diff _ _ (h.spoke i)).symm
  have d : ¬R (u 2) (u 4) := fun e =>
    (h.close_six z.toCriticalNet (h.spoke _) e).elim (h.inj.ne (by decide)) (h.inj.ne (by decide))
  obtain ⟨f,p,q,r⟩ := z.two_pairs (h.spoke 0) a b (h.inj.ne (by decide))
    (h.spoke 2) (h.spoke 4) (h.inj.ne (by decide)) (h.inj.ne (by decide))
    ⟨t _,h.inj.ne (by decide),h.inj.ne (by decide)⟩
    ⟨t _,h.inj.ne (by decide),h.inj.ne (by decide)⟩ d
  exact (h.six_holes z.toCriticalNet).from_nested (rim_rows.mpr p) q r

/-- All three pairwise sums are strictly positive, although a summand
    is not yet known to be positive at an arbitrary prescribed start. -/
theorem FullFan.two_of_three (h : FullFan R x u) (z : MaximalNet R S) :
    let A := fun s => weightAt (turn₆ u s) (holes R x) laceCode
    0 < A 1 + A 2 ∧ 0 < A 2 + A 0 ∧ 0 < A 0 + A 1 := by
  have q := h.six_holes z.toCriticalNet
  have a := h.force_nested z
  have b := (h.rotate_six 1).force_nested z
  have c := (h.rotate_six 2).force_nested z
  unfold nestCode at a b c
  rw [q.nestedTurn1] at b
  rw [q.nestedTurn2] at c
  have m := q.triangle_sum
  have l := q.pair_sum
  have s := q.turn1
  have t := q.turn2
  dsimp only [laceCode]
  rw [turn₆_zero,q.laceTurn1,q.laceTurn2]
  omega

end Frontier

end Xinghan.Plane
