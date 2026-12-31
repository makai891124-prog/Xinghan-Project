import RimProbeForkTriangle

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {a b c d i j : V} {L : V → V → Prop}

variable {e : S × S} {r w : S → Bool} {u v : S}

variable {P Q : V → Prop}


variable {A B C D : Finset V}


lemma triPin.double (v : TwoBits) : v + v = 0 :=
  (by decide : ∀ x : TwoBits, x+x = 0) _

lemma triPin.cancel (z : Neighbours R) (i : V) (B : Finset V) :
    (∑ j ∈ B, ∑ k ∈ B, triPin R i j k) = 0 := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a B h ih =>
    have f : ¬ R a a := fun t => z.diff _ _ t rfl
    have l : triPin R i a a = 0 := by simp [triPin,f]
    have q : (∑ j ∈ B, triPin R i j a) = ∑ j ∈ B, triPin R i a j :=
      Finset.sum_congr rfl fun j _ => triPin.right z i j a
    simp only [Finset.sum_insert h,Finset.sum_add_distrib,l,ih,q,zero_add,add_zero]
    exact triPin.double _

lemma triMass.pair (z : Neighbours R) (A B : Finset V) : triMass R A B B = 0 := by
  exact Finset.sum_eq_zero fun i _ => triPin.cancel z i B

lemma triMass.repeat (z : Neighbours R) (A B : Finset V) : triMass R A B A = 0 :=
  (triMass.left z A B A).trans (triMass.pair z B A)

lemma triMass.union (h : Disjoint C D) (R : V → V → Prop) (A B : Finset V) :
    triMass R A B (C ∪ D) = triMass R A B C + triMass R A B D := by
  simp only [triMass,Finset.sum_union h,Finset.sum_add_distrib]

end Frontier

end Xinghan.Plane
