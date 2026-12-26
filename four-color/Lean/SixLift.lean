import SixOppositeRing

/-!
An integer potential on either side of an opposite edge.
The mismatch from the potential difference is supported on one directed
event.  Neither the potential nor the event uses a bound on collar length.
-/

namespace Xinghan.Ten

open Classical
open Xinghan.TenLocal (norm center weight)
variable {U V : Stamp}

/-- A choice of integer representative for the shifted modular height. -/
noncomputable def acrossPot (U : Stamp) : Int :=
  if U 0 then
    if U 6 then -1 else if U 4 then 3 else if U 3 then 0 else 1
  else
    if U 3 then 6 else if U 1 then 0 else if U 4 then -1 else -2

theorem stampDial (f : Time → Int) :
    dial f = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) := by
  unfold dial
  rw [show List.finRange 10 = [0,1,2,3,4,5,6,7,8,9] by rfl]
  simp

theorem Across.left_mass (a : Across U V) (f : Time → Int) :
    mass U f = f 0 + ((if U 3 then f 3 else 0) + ((if U 4 then f 4 else 0) +
        ((if U 5 then f 5 else 0) + (if U 6 then f 6 else 0)))) := by
  have n1 : ¬ U 1 := (a.left 0 a.zero).1
  have n2 : ¬ U 2 := (a.left 0 a.zero).2
  unfold mass
  rw [stampDial]
  simp [a.zero, n1, n2, a.off7, a.lu.1, a.lu.2]

theorem Across.right_mass (a : Across U V) (f : Time → Int) :
    mass V f = (if V 1 then f 1 else 0) + ((if V 2 then f 2 else 0) +
        ((if V 3 then f 3 else 0) + ((if V 4 then f 4 else 0) + f 7))) := by
  have n5 : ¬ V 5 := fun h => (a.right 5 h).2 a.seven
  have n6 : ¬ V 6 := fun h => (a.right 6 h).1 a.seven
  unfold mass
  rw [stampDial]
  simp [a.seven, n5, n6, a.off0, a.rv.1, a.rv.2]


theorem Across.left_gaps (a : Across U V) :
    (U 3 → ¬ U 4 ∧ ¬ U 5) ∧ (U 4 → ¬ U 5 ∧ ¬ U 6) ∧ (U 5 → ¬ U 6) :=
  ⟨a.left 3, a.left 4, fun h => (a.left 5 h).1⟩

theorem Across.right_gaps (a : Across U V) :
    (V 1 → ¬ V 2 ∧ ¬ V 3) ∧ (V 2 → ¬ V 3 ∧ ¬ V 4) ∧ (V 3 → ¬ V 4) :=
  ⟨a.right 1, a.right 2, fun h => (a.right 3 h).1⟩

theorem Across.left_pot (a : Across U V) : acrossPot U = height U + 1 := by
  have gaps := a.left_gaps
  unfold height size acrossPot
  rw [ite_eq_left a.zero, a.left_mass, a.left_mass]
  simp [center, norm]
  grind

theorem Across.right_pot (a : Across U V) :
    acrossPot V % 5 = (height V + 1) % 5 := by
  have gaps := a.right_gaps
  unfold height size acrossPot
  rw [ite_eq_right a.off0, a.right_mass, a.right_mass]
  simp [center, norm]
  grind


theorem Across.left_long (a : Across U V) : Long U ↔ U 4 ∨ (U 6 ∧ ¬ U 3) := by
  have gaps := a.left_gaps
  constructor
  · intro h
    have mate : U 4 ∨ U 6 := h.partner a.zero
    have s := h.1
    unfold size at s
    rw [a.left_mass] at s
    grind
  · intro h
    refine ⟨?_, ?_⟩
    · unfold size
      rw [a.left_mass]
      grind
    · rcases h with p | ⟨p, _⟩
      · exact ⟨0, a.zero, p⟩
      · exact ⟨6, p, a.zero⟩

theorem Across.right_long (a : Across U V) : Long V ↔ V 3 ∨ (V 1 ∧ ¬ V 4) := by
  have gaps := a.right_gaps
  constructor
  · intro h
    have mate : V 1 ∨ V 3 := h.partner a.seven
    have s := h.1
    unfold size at s
    rw [a.right_mass] at s
    grind
  · intro h
    refine ⟨?_, ?_⟩
    · unfold size
      rw [a.right_mass]
      grind
    · rcases h with p | ⟨p, _⟩
      · exact ⟨3, p, a.seven⟩
      · exact ⟨7, a.seven, p⟩


theorem weight_lift (p q : Prop) (d : Int)
    (bounds : if p ∧ q then d = -3 ∨ d = 3 else -2 ≤ d ∧ d ≤ 2) :
    weight p q d = d := by
  unfold weight norm
  grind

/-- Every oriented opposite edge has a witnessed integer lift. The overlap of
the two long chords selects the branch of the modular difference. -/
theorem Across.lift (a : Across U V) :
    winding U V = acrossPot V - acrossPot U -
        10 * (if U 6 ∧ ¬ U 3 ∧ V 3 then 1 else 0) := by
  let d := acrossPot V - acrossPot U - 10 * (if U 6 ∧ ¬ U 3 ∧ V 3 then (1 : Int) else 0)
  have eq : (height V - height U) % 5 = d % 5 := by
    have h := a.right_pot
    unfold d
    rw [a.left_pot]
    omega
  unfold winding
  rw [weight_mod _ _ eq]
  apply weight_lift
  have lg := a.left_gaps
  have rg := a.right_gaps
  have g1 := a.gate.1
  have g2 := a.gate.2
  have alt3 := a.pair.1 3
  have alt4 := a.pair.1 4
  have first := first_window a.left a.pair a.zero
  have mid := middle_window a.pair (a.left 0 a.zero).2
  have last := last_window a.right a.pair a.seven
  unfold d acrossPot
  rw [a.left_long, a.right_long, ite_eq_left a.zero, ite_eq_right a.off0]
  grind

end Xinghan.Ten
