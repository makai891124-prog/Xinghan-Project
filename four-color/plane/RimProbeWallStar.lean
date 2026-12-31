import RimProbeWallCenter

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


theorem arcPorts.wall_count (g : Neighbours R) (h : Drawn R) (s : CoversNames R S)
    (d : (arcPorts R S).card + 6 = 3 * Fintype.card ↥S)
    (a : (friends R S u.val).card = 5) :
    let E := arcPorts R S
    (legalPanel E).card =
      3 * ∑ x ∈ loneSet E (spotKey u), 2 ^ gapParts E x := by
  obtain ⟨t,k⟩ := arcPorts.full_bound g h s d
  exact cutWall.power t k ((cutWall.star g u).trans a)

theorem arcPorts.wall_test (g : Neighbours R) (h : Drawn R) (s : CoversNames R S)
    (d : (arcPorts R S).card + 6 = 3 * Fintype.card ↥S)
    (a : (friends R S u.val).card = 5) :
    (loneSet (arcPorts R S) (spotKey u)).Nonempty ↔ CanUse R Quad := by
  obtain ⟨t,k⟩ := arcPorts.full_bound g h s d
  rw [←arcPorts.palette g s,cutWall.detect t k ((cutWall.star g u).trans a)]

def FiveWallGoal : Prop :=
  ∀ {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V),
    Neighbours R → Drawn R → CoversNames R S →
    (arcPorts R S).card + 6 = 3 * Fintype.card ↥S →
    ∀ u : S, (friends R S u.val).card = 5 →
      (loneSet (arcPorts R S) (spotKey u)).Nonempty

end Frontier

end Xinghan.Plane
