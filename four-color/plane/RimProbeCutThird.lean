import RimProbeCutPositive

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable [Fintype V] {A B C : Finset (V → Bool)}

theorem posShade.cube (A : Finset (V → Bool)) (p : V → Bool) :
    4 * cubeTotal (posShade A p) = cubeTotal A + 3 * markCube A p := by
  have e (r) :
      8 * signScan (posShade A p) r ^ 3 =
        signScan A r ^ 3 + signScan A (shadeMix r p) ^ 3 +
        3 * (signScan A (shadeMix r p) * signScan A r ^ 2) +
        3 * (signScan A (shadeMix (shadeMix r p) p) * signScan A (shadeMix r p) ^ 2) := by
    rw [shadeMix.double,show (8:ℤ) = 2^3 by decide,←mul_pow,posShade.spectrum]
    ring
  have z := Finset.sum_congr (s₁:=Finset.univ) rfl (fun r _ => e r)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at z
  rw [shadeMix.relabel p (fun r => signScan A r ^ 3),
    shadeMix.relabel p (fun r => signScan A (shadeMix r p) * signScan A r ^ 2)] at z
  unfold cubeTotal markCube
  omega

theorem cubeTotal.nonneg (A : Finset (V → Bool)) : 0 ≤ cubeTotal A := by
  rw [cubeTotal.joint]
  positivity

theorem markCube.floor (A : Finset (V → Bool)) (p : V → Bool) :
    -cubeTotal A ≤ 3*markCube A p := by
  have e := posShade.cube A p
  have := cubeTotal.nonneg (posShade A p)
  omega
end Frontier

end Xinghan.Plane
