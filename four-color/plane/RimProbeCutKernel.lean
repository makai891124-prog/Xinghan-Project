import RimProbeCutPicked

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable [Fintype V] {A B C : Finset (V → Bool)}

variable {e : V × V} {p q w : V → Bool}

omit [Fintype V] in
lemma shadeMix.cancel (x y z : V → Bool) : shadeMix x z = shadeMix y z ↔ x = y :=
  (show Involutive (fun a => shadeMix a z) from shadeMix.double z).injective.eq_iff

lemma fixedRows.diff (E : Finset (V × V)) (x p q : V → Bool) :
    shadeMix q p ∈ fixedRows E x ↔ uncovered E x q = uncovered E x p := by
  rw [fixedRows.mem]
  simp only [Finset.ext_iff,interiorCut.difference,Finset.notMem_empty,iff_false,not_not]

lemma fixedRows.keep (E : Finset (V × V)) (x p q : V → Bool) :
    q ∈ fixedRows E x ↔ uncovered E x (shadeMix q p) = uncovered E x p := by
  rw [←fixedRows.diff,shadeMix.double]

theorem missedOnly.card (h : p ∈ missedOnly E x e) :
    (missedOnly E x e).card = (fixedRows E x).card := by
  refine Finset.card_bij (fun q _ => shadeMix q p) ?_ ?_ ?_
  · intro q w
    rw [fixedRows.diff,missedOnly.mem.mp h,←missedOnly.mem]
    exact w
  · intro i _ j _ a
    exact (shadeMix.cancel _ _ _).mp a
  intro j a
  refine ⟨shadeMix j p,?_,shadeMix.double p j⟩
  rw [missedOnly.mem,←missedOnly.mem.mp h,←fixedRows.keep]
  exact a
end Frontier

end Xinghan.Plane
