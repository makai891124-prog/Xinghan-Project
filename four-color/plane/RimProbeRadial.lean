import RimProbeSideCount

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


variable {s r : Fin 6} {t : Six}
variable {R L : V → V → Prop} {x v w y : V} {S K : Finset V} {f : V → Hue}

abbrev oddThree := six q0 q1 q2 q1 q3 q1

def radial (u : Fin 6 → V) (T : Tables V) (s : Fin 6) : ℤ :=
  weightAt (turn₆ u s) T oddThree + weightAt (turn₆ u s) T nestCode

lemma Saturated.odd_turn (h : Saturated E u T) :
    weightAt (turn₆ u 1) T oddThree = weightAt u T tripleCode := by
  have l := h.next.trioTurn1
  rw [turn₆_twice,show (1:Fin 6)+1 = 2 from rfl,h.trioTurn2] at l
  exact l.symm

lemma Saturated.radial_one (h : Saturated E u T) :
    radial u T 1 = weightAt u T evenThree + weightAt u T innerPair := by
  rw [radial,h.odd_turn,nestCode,h.nestedTurn1]
  rfl

theorem Saturated.radial_rule (h : Saturated E u T) (s : Fin 6) :
    radial u T s + weightAt (turn₆ u s) T laceCode =
      weightAt (turn₆ u s) T oddThree + tripleMass u T := by
  rw [← h.triple_shift s,radial,add_assoc,add_comm (weightAt _ T nestCode)]
  exact congrArg (_ + ·) (h.rot s).complementary

theorem FullFan.radial_count [Fintype V] (h : FullFan R x u) (z : CriticalNet R S)
    (s : Fin 6) :
    (edgeWeight (asGraph z.simple) x (u s) (u (s-1)) (u (s+1)) : ℤ) =
      24 * radial u (holes R x) s := by
  have v := h.rotate_six (s-1)
  have a := (v.six_holes z).radial_one
  have q := v.side_count z
  rw [← a,radial,turn₆_twice,sub_add_cancel] at q
  have t : s-1+2 = s+1 := (show ∀ i : Fin 6, i-1+2 = i+1 by decide) s
  simp only [turn₆,sub_add_cancel,t,add_zero] at q
  exact q

end Frontier

end Xinghan.Plane
