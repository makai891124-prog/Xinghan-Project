import RimProbeForkPair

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


theorem triMass.single (s : a ∈ A) (t : c ∈ C) (v : b ∈ B)
    (m : R a c ∧ R c b ∧ R a b)
    (k : ∀ i ∈ A, ∀ j ∈ C, ∀ u ∈ B, R i j → R j u → R i u →
      i = a ∧ j = c ∧ u = b) :
    triMass R A C B = 1 := by
  unfold triMass triPin
  rw [Finset.sum_eq_single_of_mem a s]
  · rw [Finset.sum_eq_single_of_mem c t]
    · rw [Finset.sum_eq_single_of_mem b v]
      · exact ite_eq_left m
      intro u h n
      exact ite_eq_right fun p => n (k a s c t u h p.1 p.2.1 p.2.2).2.2
    intro j h n
    exact Finset.sum_eq_zero fun u g =>
      ite_eq_right fun p => n (k a s j h u g p.1 p.2.1 p.2.2).2.1
  intro i h n
  exact Finset.sum_eq_zero fun j l => Finset.sum_eq_zero fun u g =>
    ite_eq_right fun p => n (k i h j l u g p.1 p.2.1 p.2.2).1

end Frontier

end Xinghan.Plane
