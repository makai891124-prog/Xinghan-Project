import RimProbeCutCube

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable [Fintype V] {A B C : Finset (V → Bool)}

lemma signRow.comm (x y : V → Bool) : signRow x y = signRow y x := by
  have g : ∀ p q, bitSign p q = bitSign q p := by decide
  exact Finset.prod_congr rfl (fun _ _ => g _ _)

lemma signRow.add (x r s : V → Bool) :
    signRow x (shadeMix r s) = signRow x r * signRow x s := by
  rw [signRow.comm x,signRow.comm x r,signRow.comm x s,signRow.mix]

def spotKey (a v : V) := if v = a then true else false
def shadeKey (e : V × V) := shadeMix (spotKey e.1) (spotKey e.2)

lemma signRow.spot (x : V → Bool) (a : V) :
    signRow x (spotKey a) = bitSign (x a) true := by
  unfold signRow
  rw [Finset.prod_eq_single_of_mem a (Finset.mem_univ _)]
  · simp [spotKey]
  intro i _ k
  simp [spotKey,k,bitSign]

lemma signRow.edge (x : V → Bool) (e : V × V) :
    signRow x (shadeKey e) = 1 - 2 * (if x e.1 ≠ x e.2 then 1 else 0) := by
  rw [shadeKey,signRow.add,signRow.spot,signRow.spot]
  exact (by decide : ∀ a b, bitSign a true * bitSign b true =
    1 - 2 * (if a ≠ b then 1 else 0)) _ _

theorem signRow.near (E : Finset (V × V)) (x : V → Bool) :
    (∑ e ∈ E, signRow x (shadeKey e)) = E.card - 2*(shadeCount E x : ℤ) := by
  simp only [signRow.edge,shadeCount,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_boole]
  simp
end Frontier

end Xinghan.Plane
