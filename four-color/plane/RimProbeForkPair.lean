import RimProbeForkCancel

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


def pairedLinks (R : V → V → Prop) (S : Finset V) :=
  ∀ i j, R i j → (aroundPair R S i j).card = 2

lemma triPin.full (p : pairedLinks R S) (i j : V) : (∑ k ∈ S, triPin R i j k) = 0 := by
  by_cases h : R i j
  · have t : S.filter (fun k => R j k ∧ R i k) = aroundPair R S i j := by
      ext k
      simp only [Finset.mem_filter,aroundPair.mem]
      tauto
    have m : (∑ k ∈ S, triPin R i j k) =
        ∑ _k ∈ aroundPair R S i j, (1:TwoBits) := by
      rw [←t,Finset.sum_filter]
      simp only [triPin,h,true_and]
    rw [m,Finset.sum_const,p i j h,two_nsmul,triPin.double]
  simp [triPin,h]

lemma triMass.full (p : pairedLinks R S) (A B : Finset V) : triMass R A B S = 0 :=
  Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => triPin.full p i j

theorem triMass.outside (z : Neighbours R) (p : pairedLinks R S)
    (s : A ⊆ S) (t : B ⊆ S) (h : Disjoint A B) :
    triMass R A B (S \ (A ∪ B)) = 0 := by
  have k : A ∪ B ⊆ S := Finset.union_subset s t
  have g := triMass.union (show Disjoint (A ∪ B) (S \ (A ∪ B)) from Finset.disjoint_sdiff) R A B
  rw [Finset.union_sdiff_of_subset k,triMass.full p,triMass.union h,
      triMass.repeat z,triMass.pair z,zero_add,zero_add] at g
  exact g.symm

end Frontier

end Xinghan.Plane
