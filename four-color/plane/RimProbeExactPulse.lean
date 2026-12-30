import RimProbeExactRim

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


theorem FullFan.pulse_exact (h : FullFan R x p) (z : MaximalNet R S)
    (u : f ∈ holes R x) (v : g ∈ holes R x) (l : f ∘ p = lockB) (t : pulse f g x) :
    pairCost R (S.erase x) f q0 q2 + pairCost R (S.erase x) f q1 q2 +
      pairCost R (S.erase x) g q3 q2 + pairCost R (S.erase x) g q0 q2 = 10 := by
  have e (i) (y : i ∈ S.erase x) : keepsLast (f i) ((backName.symm ∘ g) i) := by
    simp only [keepsLast,comp_apply,Equiv.symm_apply_eq]
    exact t i (Finset.mem_erase.mp y).1
  have j : backName.symm ∘ g ∈ holes R x := rim_rows.mpr
    (fun _ _ i => backName.symm.injective.ne (rim_rows.mp v i))
  have b := cross_mix f (backName.symm ∘ g) R _ (off_pair u) (off_pair j) e
  rw [pairCost.rename,pairCost.rename] at b
  have a := h.cross_exact z l (rim_rows.mp u)
  change pairCost R (S.erase x) f q0 q2 + pairCost R (S.erase x) f q1 q2 +
      pairCost R (S.erase x) g (backName q0) (backName q3) +
      pairCost R (S.erase x) g (backName q1) (backName q3) = 10
  omega

theorem FullFan.volume_step (h : FullFan R x p) (z : MaximalNet R S)
    (u : f ∈ holes R x) (v : g ∈ holes R x) (l : f ∘ p = lockB) (t : pulse f g x) :
    volTwo R (S.erase x) f + volTwo R (S.erase x) g + pairCost R (S.erase x) f q2 q3 =
      2 * ((S.erase x).card : ℤ) - 5 := by
  have a := volTwo.count z.simple (S.erase x) f (off_pair u)
  have b := volTwo.count z.simple (S.erase x) g (off_pair v)
  have w := t.pair_equal R S
  have e := h.pulse_exact z u v l t
  rw [pairCost.reverse _ _ _ q3 q2] at e
  omega

theorem FullFan.volume_dial (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (n : ℕ) :
    volTwo R (S.erase x) (B n) + volTwo R (S.erase x) (B (n+1)) +
      pairCost R (S.erase x) (B n) q2 q3 = 2 * ((S.erase x).card : ℤ) - 5 := by
  exact (h.rotate_five (tickAt (loopTick n))).volume_step z
    (orbit_mem.mp (b n).1).1 (orbit_mem.mp (b (n+1)).1).1
    (funext (orbit_mem.mp (b n).1).2.1) (b n).2

end Frontier

end Xinghan.Plane
