import RimProbeSpotUnits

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

theorem FullFan.view_scale (h : FullFan R x p) (z : CriticalNet R S)
    (g : ∀ k, JointAt p R x k (q k)) :
    8 ∣ ((labelsOn (holes R x) p 0).card : ℤ) := by
  have a := h.joint_views z g
  rw [a.total]
  exact double_mass _ a.mass_symm (h.orbit_dvd z g)

theorem FullFan.gap_scale (h : FullFan R x p) (z : CriticalNet R S)
    (g : ∀ k, JointAt p R x k (q k)) (i j : Fin 5) :
    8 ∣ bitDistance (viewMass (holes R x) p (afterJoint q)) i j := by
  apply double_mass
  · intro β
    rw [(h.joint_views z g).mass_symm]
    have b : bitApart (oppositeBits β) i j = bitApart β i j := by
      unfold bitApart oppositeBits
      cases β i <;> cases β j <;> decide
    exact congrArg (viewMass (holes R x) p (afterJoint q) β * ·) b
  exact fun β => dvd_mul_of_dvd_left (h.orbit_dvd z g β) _

theorem FullFan.six_gap (h : FullFan R x p) (z : MaximalNet R S)
    (g : ∀ k, JointAt p R x k (q k)) (m : (friends R S (p (i+1))).card = 6) :
    let K : ℤ := (labelsOn (holes R x) p 0).card
    let M := bitDistance (viewMass (holes R x) p (afterJoint q)) i (i+1)
    8 ≤ M ∧ M+8 ≤ K ∧ 8 ∣ M ∧ 8 ∣ K-M := by
  obtain ⟨v,e⟩ := extra_point h z g (show 5 < (friends R S (p (i+1))).card by omega)
  have t := e.split_mass h z g m
  have a := h.view_scale z.toCriticalNet g
  have b := h.gap_scale z.toCriticalNet g i (i+1)
  dsimp only at t ⊢
  omega

end Frontier

end Xinghan.Plane
