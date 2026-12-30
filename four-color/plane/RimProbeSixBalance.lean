import RimProbeRadialFive

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


variable {s r : Fin 6} {t : Six}
variable {R L : V → V → Prop} {x v w y : V} {S K : Finset V} {f : V → Hue}
abbrev seqLace (u : Fin 6 → V) (T : Tables V) (s : Fin 6) :=
  weightAt (turn₆ u s) T laceCode

/-- All six equations are rotated versions of a single equality. -/
structure SixBalance (w a : Fin 6 → ℤ) (p q : ℤ) : Prop where
  total : a 0 + a 1 + a 2 = p + q
  ends : a 0 = a 3 ∧ a 1 = a 4 ∧ a 2 = a 5
  w0 : w 0 + a 0 = q + (p + q)
  w1 : w 1 + a 1 = p + (p + q)
  w2 : w 2 + a 2 = q + (p + q)
  w3 : w 3 + a 3 = p + (p + q)
  w4 : w 4 + a 4 = q + (p + q)
  w5 : w 5 + a 5 = p + (p + q)

theorem Saturated.lace_pairs (h : Saturated E u T) (s : Fin 6) :
    seqLace u T s = seqLace u T (s+3) := by
  unfold seqLace laceCode
  rw [← turn₆_twice,(h.rot s).laceTurn3]
  exact (h.rot s).opposite_lace

theorem Saturated.six_balance (h : Saturated E u T) :
    SixBalance (radial u T) (seqLace u T)
      (weightAt u T tripleCode) (weightAt u T oddThree) := by
  have q (j : Fin 6) : weightAt (turn₆ u (j+1)) T oddThree =
      weightAt (turn₆ u j) T tripleCode := by
    rw [← turn₆_twice,(h.rot _).odd_turn]
  refine ⟨?_,⟨h.lace_pairs 0,h.lace_pairs 1,h.lace_pairs 2⟩,?_,?_,?_,?_,?_,?_⟩
  · unfold seqLace laceCode
    rw [turn₆_zero,h.laceTurn1,h.laceTurn2]
    exact h.triangle_sum
  · have e := h.radial_rule 0
    unfold seqLace
    rw [turn₆_zero] at e ⊢
    exact e
  · rw [seqLace,h.radial_rule,h.odd_turn]
    rfl
  · have a : weightAt (turn₆ u 2) T oddThree = weightAt u T oddThree :=
      (q 1).trans h.trioTurn1
    rw [seqLace,h.radial_rule,a]
    rfl
  · have a : weightAt (turn₆ u 3) T oddThree = weightAt u T tripleCode :=
      (q 2).trans h.trioTurn2
    rw [seqLace,h.radial_rule,a]
    rfl
  · have a : weightAt (turn₆ u 4) T oddThree = weightAt u T oddThree :=
      (q 3).trans h.trioTurn3
    rw [seqLace,h.radial_rule,a]
    rfl
  · have a : weightAt (turn₆ u 5) T oddThree = weightAt u T tripleCode :=
      (q 4).trans h.trioTurn4
    rw [seqLace,h.radial_rule,a]
    rfl

end Frontier

end Xinghan.Plane
