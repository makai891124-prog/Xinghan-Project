import RimProbeJointOdd

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {F G : V → Bool} {L : V → ℤ} {A : Fin 5 → V → Bool}

def triField (A : Fin 5 → V → Bool) (i j : Fin 5) (a : V) :=
  A 0 a ^^ A i a ^^ A j a

def basedBit (p : Fin 5 → V) (U : V → Bool) (v : V) :=
  U v ^^ U (p 0)

lemma triField.flip (A : Fin 5 → V → Bool) (i j : Fin 5) (a b : V) :
    (triField A i j a ^^ triField A i j b) =
      (changesAt A a b 0 ^^ changesAt A a b i ^^ changesAt A a b j) := by
  unfold triField changesAt
  have t : ∀ x y z w : Bool, ((x ^^ y) ^^ (z ^^ w)) = ((x ^^ z) ^^ (y ^^ w)) := by decide
  rw [t (A 0 a ^^ A i a) (A j a) (A 0 b ^^ A i b) (A j b),
    t (A 0 a) (A i a) (A 0 b) (A i b)]

lemma basedBit.flip (p : Fin 5 → V) (U : V → Bool) (a b : V) :
    (basedBit p U a ^^ basedBit p U b) = (U a ^^ U b) := by
  exact (by decide : ∀ x y z : Bool, ((x ^^ z) ^^ (y ^^ z)) = (x ^^ y)) _ _ _

lemma basedBit.rim (p : Fin 5 → V) (U : V → Bool) (g : Fin 5 → Bool)
    (z : g 0 = false)
    (v : ∀ i, (U (p i) ^^ U (p (i+1))) = (g i ^^ g (i+1))) :
    ∀ j, basedBit p U (p j) = g j := by
  have u : basedBit p U (p 0) = g 0 := by simp [basedBit,z]
  have a (i) (l : basedBit p U (p i) = g i) :
      basedBit p U (p (i+1)) = g (i+1) := by
    have t := basedBit.flip p U (p i) (p (i+1))
    rw [v,l] at t
    exact (by decide : ∀ x y z : Bool, (x ^^ y) = (x ^^ z) → y = z) _ _ _ t
  intro j
  match j with
  | 0 => exact u
  | 1 => exact a 0 u
  | 2 => exact a 1 (a 0 u)
  | 3 => exact a 2 (a 1 (a 0 u))
  | 4 => exact a 3 (a 2 (a 1 (a 0 u)))

lemma fiveSigns.rim (h : fiveSigns A p) :
    (∀ j, basedBit p (triField A 1 2) (p j) = cutRimA j) ∧
    (∀ j, basedBit p (triField A 3 4) (p j) = cutRimB j) := by
  constructor
  · apply basedBit.rim _ _ _ rfl
    intro i
    rw [triField.flip,h,h,h]
    match i with
    | 0 | 1 | 2 | 3 | 4 => decide
  apply basedBit.rim _ _ _ rfl
  intro i
  rw [triField.flip,h,h,h]
  match i with
  | 0 | 1 | 2 | 3 | 4 => decide
end Frontier

end Xinghan.Plane
