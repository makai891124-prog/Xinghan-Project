import RimProbeSixTurns

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


variable {s r : Fin 6} {t : Six}

/-- Two crossing pairs and two nested pairs are complementary.
    The right side counts the two alternatives for a triple. -/
theorem Saturated.complementary (h : Saturated E u T) :
    weightAt u T (six q0 q1 q0 q1 q2 q3) + weightAt u T (six q0 q1 q2 q3 q2 q1) =
      weightAt u T (six q0 q1 q0 q2 q0 q3) + weightAt u T (six q0 q1 q2 q1 q3 q1) := by
  have z := (h.rot 1).test000101
  rw [h.trioCompanionTurn1,h.trioTurn1] at z
  rw [← h.test011011,h.test010110,h.test000101,z]

theorem Saturated.turn1 (h : Saturated E u T) :
    weightAt u T (six q0 q1 q2 q1 q2 q3) + weightAt u T (six q0 q1 q0 q2 q3 q2) =
      weightAt u T (six q0 q1 q0 q2 q0 q3) + weightAt u T (six q0 q1 q2 q1 q3 q1) := by
  have z := h.next.complementary
  rw [h.laceTurn1,h.nestedTurn1,h.trioTurn1] at z
  have q := h.next.trioTurn1
  rw [turn₆_twice,show (1:Fin 6)+1 = 2 from rfl,h.trioTurn2] at q
  rw [z,← q,add_comm]

theorem Saturated.turn2 (h : Saturated E u T) :
    weightAt u T (six q0 q1 q2 q3 q2 q3) + weightAt u T (six q0 q1 q2 q1 q0 q3) =
      weightAt u T (six q0 q1 q0 q2 q0 q3) + weightAt u T (six q0 q1 q2 q1 q3 q1) := by
  have z := (h.rot 2).complementary
  rw [h.laceTurn2,h.nestedTurn2,h.trioTurn2] at z
  have q := (h.rot 2).trioTurn1
  rw [turn₆_twice,show (2:Fin 6)+1 = 3 from rfl,h.trioTurn3] at q
  rw [z,← q]

/-- The two opposite arcs have exactly equal alternating mass. -/
theorem Saturated.opposite_lace (h : Saturated E u T) :
    weightAt u T (six q0 q1 q0 q1 q2 q3) = weightAt u T (six q0 q1 q2 q3 q0 q3) := by
  have z := (h.rot 3).complementary
  rw [h.laceTurn3,h.nestedTurn3,h.trioTurn3] at z
  have q := (h.rot 3).trioTurn1
  rw [turn₆_twice,show (3:Fin 6)+1 = 4 from rfl,h.trioTurn4] at q
  rw [← q,add_comm _ (weightAt u T (six q0 q1 q0 q2 q0 q3)),← h.complementary] at z
  exact (add_right_cancel z).symm

end Frontier

end Xinghan.Plane
