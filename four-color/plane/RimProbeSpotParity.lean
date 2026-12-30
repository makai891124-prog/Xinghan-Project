import RimProbeSpotScale

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

def tripleBit (β : Fin 5 → Bool) (i j k : Fin 5) : ℤ :=
  if β i = β j ∧ β j = β k then 0 else 1

lemma tripleBit_pair (β : Fin 5 → Bool) (i j k : Fin 5) :
    bitApart β i j + bitApart β j k + bitApart β i k = 2 * tripleBit β i j k := by
  unfold tripleBit bitApart
  cases β i <;> cases β j <;> cases β k <;> decide

lemma tripleBit_same (β : Fin 5 → Bool) (i j k : Fin 5) :
    tripleBit (oppositeBits β) i j k = tripleBit β i j k := by
  unfold tripleBit oppositeBits
  cases β i <;> cases β j <;> cases β k <;> decide

variable [Fintype V]

theorem FullFan.gap_parity (h : FullFan R x p) (z : CriticalNet R S)
    (g : ∀ k, JointAt p R x k (q k)) (i j k : Fin 5) :
    let d := bitDistance (viewMass (holes R x) p (afterJoint q))
    16 ∣ d i j + d j k + d i k := by
  let m := viewMass (holes R x) p (afterJoint q)
  have t : 8 ∣ ∑ β, m β * tripleBit β i j k := by
    apply double_mass
    · intro β
      unfold m
      rw [(h.joint_views z g).mass_symm,tripleBit_same]
    exact fun β => dvd_mul_of_dvd_left (h.orbit_dvd z g β) _
  have a : bitDistance m i j + bitDistance m j k + bitDistance m i k =
      2 * ∑ β, m β * tripleBit β i j k := by
    unfold bitDistance
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro β _
    rw [← mul_add,← mul_add,tripleBit_pair]
    ring
  change 16 ∣ bitDistance m i j + bitDistance m j k + bitDistance m i k
  rw [a]
  omega

end Frontier

end Xinghan.Plane
