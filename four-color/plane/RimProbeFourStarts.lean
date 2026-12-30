import RimProbePairBlocks

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {x y : V} {S : Finset V}
variable {p q : Fin 6 → V} {f : V → Hue}

variable [Fintype V]

/-- Opposite starts 0 and 3 are ruled out. Every other start occurs.
    The counts in the two remaining pairs need not be equal to one another. -/
theorem FullFan.four_starts (h : FullFan R x p) (z : MaximalNet R S)
    (a : (friends R S (p 4)).card = 5) (b : (friends R S (p 5)).card = 5) :
    let A := fun i => weightAt (turn₆ p i) (holes R x) laceCode
    A 0 = 0 ∧ A 3 = 0 ∧ 0 < A 1 ∧ 0 < A 2 ∧ A 1 = A 4 ∧ A 2 = A 5 := by
  let A := fun i => weightAt (turn₆ p i) (holes R x) laceCode
  have q := h.two_of_three z
  have e : A 0 = 0 := by unfold A;rw [turn₆_zero];exact h.pair_blocks z a b
  have f (i) : A i = A (i+3) := by
    have t := (h.six_holes z.toCriticalNet).rot i
    unfold A laceCode
    rw [← turn₆_twice,t.laceTurn3]
    exact t.opposite_lace
  have l : 0 < A 2 + A 0 := q.2.1
  have r : 0 < A 0 + A 1 := q.2.2
  rw [e,add_zero] at l
  rw [e,zero_add] at r
  exact ⟨e,(f 0).symm.trans e,r,l,f 1,f 2⟩

/-- No three consecutive degree-five vertices on a six-rim. -/
theorem FullFan.no_three (h : FullFan R x p) (z : MaximalNet R S)
    (a : (friends R S (p 4)).card = 5) (b : (friends R S (p 5)).card = 5)
    (c : (friends R S (p 0)).card = 5) : False :=
  (ne_of_gt (h.four_starts z a b).2.2.1) ((h.rotate_six 1).pair_blocks z b c)

theorem FullFan.no_three_at (h : FullFan R x p) (z : MaximalNet R S) (i : Fin 6)
    (a : (friends R S (p i)).card = 5) (b : (friends R S (p (i+1))).card = 5)
    (c : (friends R S (p (i+2))).card = 5) : False := by
  apply (h.rotate_six (i+2)).no_three z
  · rwa [turn₆,(show ∀ i : Fin 6, i+2+4 = i by decide) i]
  · rwa [turn₆,(show ∀ i : Fin 6, i+2+5 = i+1 by decide) i]
  rwa [turn₆,add_zero]

end Frontier

end Xinghan.Plane
