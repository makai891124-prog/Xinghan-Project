import RimProbeOppositeLace

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


variable {s r : Fin 6} {t : Six}

/-- The three starts modulo half a turn have the same total as the
    two possible parities of a threefold repetition. -/
theorem Saturated.triangle_sum (h : Saturated E u T) :
    weightAt u T (six q0 q1 q0 q1 q2 q3) + weightAt u T (six q0 q1 q2 q1 q2 q3) +
      weightAt u T (six q0 q1 q2 q3 q2 q3) = weightAt u T (six q0 q1 q0 q2 q0 q3) +
      weightAt u T (six q0 q1 q2 q1 q3 q1) := by
  have m := h.next.laceTurn3
  rw [turn₆_twice,show (1:Fin 6)+3 = 4 from rfl,h.laceTurn4,
    ← h.next.opposite_lace,h.laceTurn1] at m
  have n := (h.rot 2).laceTurn3
  rw [turn₆_twice,show (2:Fin 6)+3 = 5 from rfl,h.laceTurn5,
    ← (h.rot 2).opposite_lace,h.laceTurn2] at n
  have r := h.test010101
  rw [← h.opposite_lace,m,n] at r
  have a := h.complementary
  have b := h.turn1
  have c := h.turn2
  omega

theorem Saturated.pair_sum (h : Saturated E u T) :
    weightAt u T (six q0 q1 q2 q3 q2 q1) = weightAt u T (six q0 q1 q2 q1 q2 q3) +
      weightAt u T (six q0 q1 q2 q3 q2 q3) := by
  have a := h.complementary
  have b := h.triangle_sum
  omega

theorem Saturated.crossing_split (h : Saturated E u T) :
    weightAt u T (six q0 q1 q2 q3 q1 q2) = weightAt u T (six q0 q1 q2 q1 q2 q3) +
      weightAt u T (six q0 q1 q2 q3 q2 q3) := h.test011011.trans h.pair_sum

theorem Saturated.signed_law (h : Saturated E u T) :
    2 * (weightAt u T (six q0 q1 q0 q2 q0 q3) + weightAt u T (six q0 q1 q2 q1 q3 q1)) =
      weightAt u T (six q0 q1 q2 q3 q2 q1) + weightAt u T (six q0 q1 q0 q2 q3 q2) + weightAt u T (six q0 q1 q2 q1 q0 q3) := by
  have a := h.complementary
  have b := h.turn1
  have c := h.turn2
  have k := h.triangle_sum
  omega

end Frontier

end Xinghan.Plane
