import RimProbeEvenZero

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

theorem evenTrace.positive (E : Finset (V × V)) (t : ℕ) :
    0 < evenTrace E t ↔ (cleanCuts E t).Nonempty := by
  rw [evenTrace.total,Int.natCast_pos]
  constructor
  · contrapose!
    intro h
    simp [h]
  exact fun h => Finset.sum_pos (fun x _ => by positivity) h

omit [Fintype V] in
theorem arcPorts.trace (g : Neighbours R) (h : Drawn R) (s : CoversNames R S)
    (d : (arcPorts R S).card + 6 = 3 * Fintype.card ↥S) :
    evenTrace (arcPorts R S) (S.card-2) = (legalPanel (arcPorts R S)).card := by
  rw [evenTrace.total,arcPorts.total_rows g h s d]

end Frontier

end Xinghan.Plane
