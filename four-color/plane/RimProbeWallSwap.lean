import RimProbeWallEntry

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

theorem fieldVote.total (E : Finset (V × V)) :
    (legalPanel E).card = ∑ x, ∑ y, fieldVote E x y := by
  let g (f : V → Hue) : ℕ := if edgeLegal E f then 1 else 0
  have a : (legalPanel E).card = ∑ f, g f := by
    simp only [g,Finset.sum_boole,Nat.cast_id]
    rfl
  rw [a,←Fintype.sum_prod_type' (fieldVote E)]
  exact Fintype.sum_bijective splitHues splitHues.bijective _ _ (fun _ => rfl)

lemma fieldVote.second (E : Finset (V × V)) (z : V → Bool) :
    (∑ x, ∑ y, wallVote E z y * fieldVote E x y) =
    ∑ x, ∑ y, wallVote E z x * fieldVote E x y := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    congrArg _ (fieldVote.symm E y x)

lemma fieldVote.third (E : Finset (V × V)) (z : V → Bool) :
    (∑ x, ∑ y, wallVote E z (shadeMix x y) * fieldVote E x y) =
    ∑ x, ∑ y, wallVote E z x * fieldVote E x y := by
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun x y => wallVote E z x * fieldVote E x y)]
  apply Finset.sum_congr rfl
  intro y _
  have w : Involutive (fun x => shadeMix x y) := shadeMix.double y
  exact Fintype.sum_bijective _ w.bijective _ _ (fun x => by rw [fieldVote.mix])

end Frontier

end Xinghan.Plane
