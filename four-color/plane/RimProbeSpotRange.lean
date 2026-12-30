import RimProbeSpotLoop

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

def jointGap (R : V → V → Prop) (x : V) (p q : Fin 5 → V) :=
  bitDistance (viewMass (holes R x) p (afterJoint q))

def rootLevel (R : V → V → Prop) (x : V) (p : Fin 5 → V) : ℤ :=
  (labelsOn (holes R x) p 0).card

theorem FullFan.gap_range (h : FullFan R x p) (z : CriticalNet R S)
    (g : ∀ k, JointAt p R x k (q k)) (i j : Fin 5) :
    0 ≤ jointGap R x p q i j ∧ jointGap R x p q i j ≤ rootLevel R x p := by
  have l := h.joint_views z g
  have a := l.bounded i j
  rw [l.metric] at a
  unfold jointGap rootLevel
  omega

theorem FullFan.gap_level (h : FullFan R x p) (z : MaximalNet R S)
    (g : ∀ k, JointAt p R x k (q k)) (m : (friends R S (p (i+1))).card = 6)
    (n : (holes R x).card < 2880) :
    rootLevel R x p = 16 ∧ jointGap R x p q i (i+1) = 8 := by
  have a := h.six_gap z g m
  have b := h.spot_total z.toCriticalNet
  dsimp only at a
  unfold rootLevel jointGap
  omega

theorem FullFan.two_sixes (h : FullFan R x p) (z : MaximalNet R S)
    (g : ∀ k, JointAt p R x k (q k)) (m : (friends R S (p (i+1))).card = 6)
    (u : (friends R S (p (i+2))).card = 6) (n : (holes R x).card < 2880) :
    jointGap R x p q i (i+2) = 0 ∨ jointGap R x p q i (i+2) = 16 := by
  have a := h.gap_level z g m n
  have b := h.gap_level z g (i:=i+1) (by rw [add_assoc];exact u) n
  rw [show i+1+1=i+2 by rw [add_assoc];rfl] at b
  have c := h.gap_parity z.toCriticalNet g i (i+1) (i+2)
  have d := h.gap_range z.toCriticalNet g i (i+2)
  change 16 ∣ jointGap R x p q i (i+1) + jointGap R x p q (i+1) (i+2) +
    jointGap R x p q i (i+2) at c
  omega

end Frontier

end Xinghan.Plane
