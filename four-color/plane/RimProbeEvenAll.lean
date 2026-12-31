import RimProbeEvenDraw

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

def rowSolutions (E : Finset (V × V)) (x : V → Bool) :=
  Finset.univ.filter fun y => edgeLegal E (shadeHue x y)

lemma rowSolutions.mem : y ∈ rowSolutions E x ↔ edgeLegal E (shadeHue x y) := by
  simp [rowSolutions]

lemma rowSolutions.count (E : Finset (V × V)) (x : V → Bool) :
    (rowSolutions E x).card = ∑ y, fieldVote E x y := by
  simp only [fieldVote,Finset.sum_boole,Nat.cast_id]
  rfl

theorem rowSolutions.power (k : edgeLegal E (shadeHue x y)) :
    (rowSolutions E x).card = 2 ^ gapParts E x := by
  rw [←fixedRows.power]
  have q (w : V → Bool) : shadeMix w y ∈ fixedRows E x ↔ w ∈ rowSolutions E x := by
    rw [fixedRows.diff,uncovered.none.mpr k,uncovered.none,rowSolutions.mem]
  refine Finset.card_bij (fun w _ => shadeMix w y) (fun w h => (q w).mpr h)
    (fun _ _ _ _ m => (shadeMix.cancel _ _ _).mp m) ?_
  intro w h
  refine ⟨shadeMix w y,(q _).mp ?_,shadeMix.double y w⟩
  rw [shadeMix.double]
  exact h

end Frontier

end Xinghan.Plane
