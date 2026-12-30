import RimProbeTriplePositive

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


variable {s r : Fin 6} {t : Six}
variable {R L : V → V → Prop} {x v w y : V} {S K : Finset V} {f : V → Hue}

def laceCode := six q0 q1 q0 q1 q2 q3
def backCode := six q0 q1 q2 q3 q0 q3
def tripleCode := six q0 q1 q0 q2 q0 q3
def nestCode := six q0 q1 q2 q3 q2 q1

theorem Saturated.two_directions (h : Saturated E u T) (v : T.Nonempty) :
    ∃ s : Fin 6, s.val < 3 ∧
      0 < weightAt (turn₆ u s) T laceCode ∧ 0 < weightAt (turn₆ u s) T backCode := by
  have both (s : Fin 6) (q : s.val < 3) (a : 0 < weightAt (turn₆ u s) T laceCode) :
      ∃ s : Fin 6, s.val < 3 ∧ 0 < weightAt (turn₆ u s) T laceCode ∧
        0 < weightAt (turn₆ u s) T backCode :=
    ⟨s,q,a,by unfold backCode;rw [← (h.rot s).opposite_lace];exact a⟩
  rcases h.some_lace v with a|a|a
  · exact both 0 (by decide) (by rwa [turn₆_zero])
  · exact both 1 (by decide) (by rwa [laceCode,h.laceTurn1])
  exact both 2 (by decide) (by rwa [laceCode,h.laceTurn2])

lemma Saturated.some_triple (h : Saturated E u T) (v : T.Nonempty) :
    ∃ s : Fin 6, s.val < 2 ∧ 0 < weightAt (turn₆ u s) T tripleCode := by
  have p := h.triple_positive v
  unfold tripleMass at p
  rw [← h.trioTurn1] at p
  by_cases t : 0 < weightAt u T tripleCode
  · exact ⟨0,by decide,by rwa [turn₆_zero]⟩
  exact ⟨1,by decide,by unfold tripleCode at *;omega⟩

variable [Fintype V]

/-- The starting colouring is universally quantified. The three outcomes
    are reached from it separately, in the same graph with the centre erased. -/
theorem FullFan.sector_routes (h : FullFan R x u) (z : CriticalNet R S)
    (v : Kempe.Proper (omitAt R x) f) :
    (∃ s : Fin 6, s.val < 3 ∧
      navigable (omitAt R x) (turn₆ u s) f laceCode ∧
      navigable (omitAt R x) (turn₆ u s) f backCode) ∧
    (∃ r : Fin 6, r.val < 2 ∧ navigable (omitAt R x) (turn₆ u r) f tripleCode) := by
  have b := h.six_sector z v
  have q : (sector (omitAt R x) f).Nonempty := ⟨f,sector_mem.mpr (connect_refl _)⟩
  simp only [← six_orbit_pos]
  exact ⟨b.two_directions q,b.some_triple q⟩

end Frontier

end Xinghan.Plane
