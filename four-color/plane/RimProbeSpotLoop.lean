import RimProbeSpotParity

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

theorem FullFan.gap_loop (h : FullFan R x p) (z : CriticalNet R S)
    (g : ∀ k, JointAt p R x k (q k)) :
    16 ∣ ∑ i, bitDistance (viewMass (holes R x) p (afterJoint q)) i (i+1) := by
  have a := h.gap_parity z g 0 1 2
  have b := h.gap_parity z g 0 2 3
  have c := h.gap_parity z g 0 3 4
  have u := h.gap_scale z g 0 2
  have w := h.gap_scale z g 0 3
  dsimp only at a b c
  rw [table5]
  let d := bitDistance (viewMass (holes R x) p (afterJoint q))
  change 16 ∣ d 0 1 + d 1 2 + d 2 3 + d 3 4 + d 4 0
  have e : d 4 0 = d 0 4 := bitDistance_sym _ _ _
  rw [e]
  unfold d
  omega

theorem FullFan.six_floor (h : FullFan R x p) (z : MaximalNet R S)
    (m : (friends R S (p s)).card = 6) :
    1920 ≤ (holes R x).card ∧ 960 ∣ (holes R x).card := by
  obtain ⟨q,g⟩ := h.all_joints z
  have d := h.six_gap z g (i:=s-1) (by rwa [sub_add_cancel])
  have a := h.spot_total z.toCriticalNet
  have b := h.view_scale z.toCriticalNet g
  dsimp only at d
  omega

end Frontier

end Xinghan.Plane
