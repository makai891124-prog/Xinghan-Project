import RimProbeSideMirror

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable [Fintype V]
variable {s i j : Fin 5} {r l₁ l₂ : Hue}


theorem FullFan.any_opposites (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (n : ℕ) :
    let C := pairCost R (S.erase x) (B n)
    C q0 q1 + C q2 q3 = 6 ∧ C q0 q3 + C q1 q2 = 6 ∧ C q0 q2 + C q1 q3 = 4 :=
  (h.rotate_five (tickAt (loopTick n))).opposite_sums z (orbit_mem.mp (b n).1).1
    (funext (orbit_mem.mp (b n).1).2.1)

theorem FullFan.all_costs
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) (n : ℕ) :
    let C := pairCost R (S.erase x) (B n)
    C q0 q1 = 4 ∧ C q0 q3 = 4 ∧ C q1 q2 = 2 ∧ C q2 q3 = 2 ∧
      C q0 q2 = (if rests x B n then 2 else 4) ∧ C q1 q3 = (if rests x B n then 2 else 0) := by
  have ⟨a,e,f⟩ := h.any_opposites z b n
  have ⟨m,v,_⟩ := h.costs_tight z k c d b n
  have t := (b n).2.pair_equal R S
  have u := (h.costs_tight z k c d b (n+1)).2.1
  unfold room02 at m
  intro C
  unfold C
  split_ifs at * <;> omega
end Frontier

end Xinghan.Plane
