import RimProbeSideSix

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


def diskOffset (R : V → V → Prop) (S : Finset V) (x : V) (f : V → Hue) :=
  ((S.erase x).card:ℤ) - 3 - volTwo R (S.erase x) f

theorem FullFan.front_cost (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (n : ℕ) :
    pairCost R (S.erase x) (B n) q2 q3 =
      1 + diskOffset R S x (B n) + diskOffset R S x (B (n+1)) := by
  have t := h.volume_dial z b n
  unfold diskOffset
  omega

def offsetPattern (C : Hue → Hue → ℤ) (r t u : ℤ) : Prop :=
  C q0 q1 = 5 - t - u ∧ C q2 q3 = 1 + t + u ∧
  C q0 q3 = 5 - r - t ∧ C q1 q2 = 1 + r + t ∧
  C q0 q2 = 4 - r - u ∧ C q1 q3 = r + u

theorem FullFan.read_three (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (n : ℕ) :
    offsetPattern (pairCost R (S.erase x) (B (n+1)))
      (diskOffset R S x (B n)) (diskOffset R S x (B (n+1))) (diskOffset R S x (B (n+2))) := by
  have e := h.front_cost z b n
  rw [(b n).2.pair_equal] at e
  have a := h.front_cost z b (n+1)
  rw [show n+1+1=n+2 by rfl] at a
  have ⟨i,j,k⟩ := h.any_opposites z b (n+1)
  have m := volTwo.count z.simple (S.erase x) (B (n+1))
    (off_pair (orbit_mem.mp (b (n+1)).1).1)
  unfold offsetPattern
  unfold diskOffset at *
  omega
end Frontier

end Xinghan.Plane
