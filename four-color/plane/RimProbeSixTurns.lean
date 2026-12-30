import RimProbeFourCells
import RimProbeWideCells

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


variable {s r : Fin 6} {t : Six}

lemma Saturated.trioTurn1 (h : Saturated E u T) :
    weightAt (turn₆ u 1) T (six q0 q1 q0 q2 q0 q3) = weightAt u T (six q0 q1 q2 q1 q3 q1) := by
  rw [← six_rotate_read u T 1 (six q0 q1 q2 q1 q3 q1)]
  exact (h.rot 1).relabel (perm6 q1 q2 q3 q0 (palette q3 q0 q1 q2) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl)

lemma Saturated.trioTurn2 (h : Saturated E u T) :
    weightAt (turn₆ u 2) T (six q0 q1 q0 q2 q0 q3) = weightAt u T (six q0 q1 q0 q2 q0 q3) := by
  rw [← six_rotate_read u T 2 (six q0 q1 q0 q2 q0 q3)]
  exact (h.rot 2).relabel (perm6 q0 q2 q3 q1 (palette q0 q3 q1 q2) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl)

lemma Saturated.trioTurn3 (h : Saturated E u T) :
    weightAt (turn₆ u 3) T (six q0 q1 q0 q2 q0 q3) = weightAt u T (six q0 q1 q2 q1 q3 q1) := by
  rw [← six_rotate_read u T 3 (six q0 q1 q2 q1 q3 q1)]
  exact (h.rot 3).relabel (perm6 q1 q3 q0 q2 (palette q2 q0 q3 q1) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl)

lemma Saturated.trioTurn4 (h : Saturated E u T) :
    weightAt (turn₆ u 4) T (six q0 q1 q0 q2 q0 q3) = weightAt u T (six q0 q1 q0 q2 q0 q3) := by
  rw [← six_rotate_read u T 4 (six q0 q1 q0 q2 q0 q3)]
  exact (h.rot 4).relabel (perm6 q0 q3 q1 q2 (palette q0 q2 q3 q1) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl)

lemma Saturated.trioCompanionTurn1 (h : Saturated E u T) :
    weightAt (turn₆ u 1) T (six q0 q1 q0 q2 q1 q3) = weightAt u T (six q0 q1 q2 q1 q3 q2) := by
  rw [← six_rotate_read u T 1 (six q0 q1 q2 q1 q3 q2)]
  exact (h.rot 1).relabel (perm6 q1 q2 q3 q0 (palette q3 q0 q1 q2) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl)

lemma Saturated.nestedTurn1 (h : Saturated E u T) :
    weightAt (turn₆ u 1) T (six q0 q1 q2 q3 q2 q1) = weightAt u T (six q0 q1 q0 q2 q3 q2) := by
  rw [← six_rotate_read u T 1 (six q0 q1 q0 q2 q3 q2)]
  exact (h.rot 1).relabel (perm6 q1 q0 q2 q3 (palette q1 q0 q2 q3) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl)

lemma Saturated.nestedTurn2 (h : Saturated E u T) :
    weightAt (turn₆ u 2) T (six q0 q1 q2 q3 q2 q1) = weightAt u T (six q0 q1 q2 q1 q0 q3) := by
  rw [← six_rotate_read u T 2 (six q0 q1 q2 q1 q0 q3)]
  exact (h.rot 2).relabel (perm6 q2 q1 q0 q3 (palette q2 q1 q0 q3) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl)

lemma Saturated.nestedTurn3 (h : Saturated E u T) :
    weightAt (turn₆ u 3) T (six q0 q1 q2 q3 q2 q1) = weightAt u T (six q0 q1 q2 q3 q2 q1) := by
  rw [← six_rotate_read u T 3 (six q0 q1 q2 q3 q2 q1)]
  exact (h.rot 3).relabel (perm6 q3 q2 q1 q0 (palette q3 q2 q1 q0) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl)

lemma Saturated.laceTurn1 (h : Saturated E u T) :
    weightAt (turn₆ u 1) T (six q0 q1 q0 q1 q2 q3) = weightAt u T (six q0 q1 q2 q1 q2 q3) := by
  rw [← six_rotate_read u T 1 (six q0 q1 q2 q1 q2 q3)]
  exact (h.rot 1).relabel (perm6 q1 q2 q3 q0 (palette q3 q0 q1 q2) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl)

lemma Saturated.laceTurn2 (h : Saturated E u T) :
    weightAt (turn₆ u 2) T (six q0 q1 q0 q1 q2 q3) = weightAt u T (six q0 q1 q2 q3 q2 q3) := by
  rw [← six_rotate_read u T 2 (six q0 q1 q2 q3 q2 q3)]
  exact (h.rot 2).relabel (perm6 q2 q3 q0 q1 (palette q2 q3 q0 q1) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl)

lemma Saturated.laceTurn3 (h : Saturated E u T) :
    weightAt (turn₆ u 3) T (six q0 q1 q0 q1 q2 q3) = weightAt u T (six q0 q1 q2 q3 q0 q3) := by
  rw [← six_rotate_read u T 3 (six q0 q1 q2 q3 q0 q3)]
  exact (h.rot 3).relabel (perm6 q3 q0 q1 q2 (palette q1 q2 q3 q0) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl)

lemma Saturated.laceTurn4 (h : Saturated E u T) :
    weightAt (turn₆ u 4) T (six q0 q1 q0 q1 q2 q3) = weightAt u T (six q0 q1 q2 q3 q0 q1) := by
  rw [← six_rotate_read u T 4 (six q0 q1 q2 q3 q0 q1)]
  exact (h.rot 4).relabel (perm6 q0 q1 q2 q3 (palette q0 q1 q2 q3) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl)

lemma Saturated.laceTurn5 (h : Saturated E u T) :
    weightAt (turn₆ u 5) T (six q0 q1 q0 q1 q2 q3) = weightAt u T (six q0 q1 q0 q2 q3 q1) := by
  rw [← six_rotate_read u T 5 (six q0 q1 q0 q2 q3 q1)]
  exact (h.rot 5).relabel (perm6 q1 q0 q2 q3 (palette q1 q0 q2 q3) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl)

end Frontier

end Xinghan.Plane
