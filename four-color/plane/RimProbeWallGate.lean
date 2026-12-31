import RimProbeWallSwap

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

def wallErrors (E : Finset (V × V)) (z x : V → Bool) :=
  Finset.univ.filter fun y => uncovered E x y = interiorCut E x z

def wallCount (E : Finset (V × V)) (z : V → Bool) :=
  ∑ x, wallVote E z x * (wallErrors E z x).card

lemma wallErrors.flip (E : Finset (V × V)) (z x : V → Bool) :
    (wallErrors E z x).card = ∑ y, fieldVote E x y := by
  let g := fun y => if uncovered E x y = interiorCut E x z then (1:ℕ) else 0
  have q : (wallErrors E z x).card = ∑ y, g y := by
    simp only [g,Finset.sum_boole,Nat.cast_id]
    rfl
  rw [q]
  have b : Involutive (fun y => shadeMix y z) := shadeMix.double z
  symm
  exact Fintype.sum_bijective _ b.bijective _ _ (fun y => by simp [g,fieldVote,uncovered.flip])

lemma wallErrors.single (s : interiorCut E x z = {e}) :
    wallErrors E z x = missedOnly E x e := by
  unfold wallErrors missedOnly
  rw [s]

end Frontier

end Xinghan.Plane
