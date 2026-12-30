import RimProbeClockAlternate

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable {j : Fin 5} {c d : Bool}


variable {U W J : Finset V}

variable {l r₀ : Hue}

variable {γ δ η : Fin 5 → Bool}

open Xinghan.Ten
variable {J : V → Stamp} {A : Time → V → Hue}

variable {B : ℕ → V → Hue}
variable {c₀ : Hue}

lemma vertex_at (a : f ∈ orbitRows T p y s β) (i : Fin 5) :
    f (p i) = lockB (i-s) := by
  simpa only [show s+(i-s) = i by simp] using (orbit_mem.mp a).2.1 (i-s)

lemma one_of_three : ∀ (i : Fin 5) (c d : Bool),
    (lockB i = q0 ∨ lockB i = q2) ∨
    (sideHue (i-1) c = q0 ∨ sideHue (i-1) c = q2) ∨
    (sideHue i d = q0 ∨ sideHue i d = q2) := by decide

def marked02 (f : V → Hue) (v : V) := f v = q0 ∨ f v = q2

theorem joint_protect (a : f ∈ orbitRows T p (afterJoint q) s β) (i : Fin 5) :
    marked02 f (p i) ∨ marked02 f (q i) ∨ marked02 f (q (i+1)) := by
  have t := orbit_at a (i-1)
  rw [afterJoint,sub_add_cancel,show i-1-s=i-s-1 from sub_right_comm i 1 s] at t
  have d := orbit_at a i
  rw [afterJoint] at d
  unfold marked02
  rw [vertex_at a,t,d]
  exact one_of_three _ _ _

lemma one_near : ∀ a b c : Hue, (a = q1 ↔ b = q1) → (a = q3 ↔ b = q3) →
    (c = q0 ∨ c = q2) → c ≠ a → c ≠ b → a = b := by decide
end Frontier

end Xinghan.Plane
