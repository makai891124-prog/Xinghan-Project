import RimProbeSeatFold

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {M : V → Fin 5 → Prop} {i j k l r : Fin 5} {g d : V → Fin 5}

variable {B : ℕ → V → Hue} {n : ℕ} {q y : Fin 5 → V} {β : Fin 5 → Bool}

open Xinghan.Ten

variable [Fintype V]

theorem FullFan.even_start
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) :
    ∃ n, (n = 0 ∨ n = 5) ∧ EvenTape R x p (marksFrom B n) (fromTick B n) := by
  obtain ⟨n,u,r⟩ : ∃ n, (n = 0 ∨ n = 5) ∧ rests x B n := by
    by_cases w : rests x B 0
    · exact ⟨0,.inl rfl,w⟩
    exact ⟨5,.inr rfl,(h.five_opposite z k d b c 0).mpr w⟩
  refine ⟨n,u,b.even_tape (no_apex_on_rim z.simple h.toApexRim) ?_ ?_⟩
  · rcases u with rfl|rfl <;> rfl
  intro j
  induction j with
  | zero => exact r
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,h.rests_alternate z k d b c (n+2*j+1),
      h.rests_alternate z k d b c (n+2*j),not_not]
    exact ih

theorem FullFan.fork_cycle
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) :
    ∃ n a, (n = 0 ∨ n = 5) ∧ fullFork (marksFrom B n) R x a ∧
      rotorAt (fromTick B n) a := by
  obtain ⟨n,r,w⟩ := h.even_start z k c d b
  obtain ⟨a,u,l⟩ := h.rotor z w
  exact ⟨n,a,r,u,l⟩
end Frontier

end Xinghan.Plane
