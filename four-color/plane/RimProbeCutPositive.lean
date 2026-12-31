import RimProbeCutRead

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable [Fintype V] {A B C : Finset (V → Bool)}

def posShade (A : Finset (V → Bool)) (p : V → Bool) :=
  A.filter fun x => signRow x p = 1

lemma signRow.pm (x p : V → Bool) :
    signRow x p = 1 ∨ signRow x p = -1 := by
  have h : signRow x p * signRow x p = 1 := by
    rw [signRow.mix]
    simp [signRow,shadeMix,bitSign]
  exact mul_self_eq_one_iff.mp h

theorem posShade.spectrum (A : Finset (V → Bool)) (p r : V → Bool) :
    2 * signScan (posShade A p) r = signScan A r + signScan A (shadeMix r p) := by
  unfold signScan posShade
  rw [Finset.sum_filter,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [signRow.add]
  rcases signRow.pm x p with e|e <;> rw [e] <;> norm_num
  ring

omit [Fintype V] in
lemma shadeMix.double (p x : V → Bool) : shadeMix (shadeMix x p) p = x := by
  funext i
  exact (by decide : ∀ a b : Bool, ((a ^^ b) ^^ b) = a) _ _

lemma shadeMix.relabel (p : V → Bool) (q : (V → Bool) → ℤ) :
    (∑ r, q (shadeMix r p)) = ∑ r, q r := by
  let w := fun r => shadeMix r p
  have k : Involutive w := shadeMix.double p
  exact Fintype.sum_bijective w k.bijective _ _ (fun _ => rfl)
end Frontier

end Xinghan.Plane
