import RimProbeSpotTotal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable [Fintype V]

theorem ExtraAt.split_mass (e : ExtraAt R x p q (i+1) v)
    (h : FullFan R x p) (z : MaximalNet R S)
    (g : ∀ k, JointAt p R x k (q k)) (m : (friends R S (p (i+1))).card = 6) :
    let U := roundSix x p q (i+1) v
    let H := holes R (p (i+1))
    let K : ℤ := (labelsOn (holes R x) p 0).card
    let M := bitDistance (viewMass (holes R x) p (afterJoint q)) i (i+1)
    M = weightAt U H nestCode ∧
    K - M = weightAt U H oddThree ∧
    0 < M ∧ M < K := by
  let U := roundSix x p q (i+1) v
  have f : FullFan R (p (i+1)) U := e.six_fan h z g m
  have l := z.toCriticalNet
  have a := f.radial_five (s:=0) l (h.card l)
  have y : ((holes R x).card:ℤ) = 120 *
      (weightAt U (holes R (p (i+1))) oddThree +
       weightAt U (holes R (p (i+1))) nestCode) := by
    rw [radial,turn₆_zero] at a
    exact a
  rw [h.spot_total l] at y
  have b := f.force_nested z
  have w := (f.rotate_six 1).force_triple l
  unfold tripleCode at w
  rw [(f.six_holes l).trioTurn1] at w
  have r : 0 < weightAt U (holes R (p (i+1))) oddThree := w
  have t := e.weight h z g m
  change bitDistance (viewMass (holes R x) p (afterJoint q)) i (i+1) =
    weightAt U (holes R (p (i+1))) nestCode at t
  refine ⟨t,?_,t.symm ▸ b,?_⟩
  · change _ - _ = weightAt U (holes R (p (i+1))) oddThree
    omega
  omega

end Frontier

end Xinghan.Plane
