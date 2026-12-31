import RimProbeApartMap

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}

variable {d₁ d₂ : S → Hue} {W : S → Prop} {F H B : Finset S}

variable {T : Prop} {P : S ⊕ S → Prop} {p₀ p₁ : S ⊕ S}

variable {C : Finset S}

variable {r : Fin 5 → S} {a₀ : Hue}

/-- The slot i is ignored. Two colours are left unused among its neighbours.
    The slot value in z itself is arbitrary. -/
def twoRoom (R : V → V → Prop) (i : S) : Prop :=
  ∃ (z : S → Hue) (a b : Hue), a ≠ b ∧
    (∀ j w : S, j ≠ i → w ≠ i → R j w → z j ≠ z w) ∧
    (∀ j : S, R i j → z j ≠ a ∧ z j ≠ b)

lemma twoRoom.enter (m : Neighbours R) {a : Hue}
    (h : ∀ j w : S, j ≠ i → w ≠ i → R j w → z j ≠ z w)
    (q : ∀ j : S, R i j → z j ≠ a) :
    edgeLegal (arcPorts R S) (Function.update z i a) := by
  apply (arcPorts.proper m).mpr
  intro u v e
  by_cases p : u = i
  · subst u
    have r : v ≠ i := fun o => m.diff _ _ e (congrArg Subtype.val o.symm)
    rw [Function.update_self,Function.update_of_ne r]
    exact (q v e).symm
  rw [Function.update_of_ne p]
  by_cases y : v = i
  · subst v
    rw [Function.update_self]
    exact q u (m.back _ _ e)
  rw [Function.update_of_ne y]
  exact h _ _ p y e

lemma twoRoom.can_choose (m : Neighbours R) (r : twoRoom R i) :
    ¬forcesHere R i := by
  obtain ⟨z,a,b,e,h,q⟩ := r
  intro k
  have c := k _ _ (twoRoom.enter m h (a:=a) (fun _ y => (q _ y).1))
    (twoRoom.enter m h (a:=b) (fun _ y => (q _ y).2))
    (fun _ u => by rw [Function.update_of_ne u,Function.update_of_ne u])
  rw [Function.update_self,Function.update_self] at c
  exact e c

end Frontier

end Xinghan.Plane
