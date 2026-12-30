import RimProbeNearChange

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

variable [Fintype V]

def twoDirections (M : (Fin 5 → Bool) → ℤ) :=
  ∀ β, M β = 4 → ∀ s : Fin 5, ∃ i, i ≠ s ∧ 0 < M (changeBit β i)

theorem FullFan.directions (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ j, JointAt p R x j (q j)) :
    twoDirections (viewMass (holes R x) p (afterJoint q)) := by
  intro β b s
  have m := (h.joint_views z k).mass_symm
  obtain ⟨i,u,v⟩ := h.nearby_except z k (β:=β) (by rw [b];decide) s
  refine ⟨i,u,?_⟩
  rcases v with v|v
  · exact h.one_step_bit z k b v
  have t := h.one_step_bit z k ((m β).trans b) v
  rwa [changeBit_opp,m] at t

def evenRead (M : (Fin 5 → Bool) → ℤ) :=
  (∀ β, 0 ≤ M β) ∧ (∀ β, 4 ∣ M β) ∧ (∀ β, M (oppositeBits β) = M β)

theorem FullFan.even_labels (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ j, JointAt p R x j (q j)) :
    evenRead (viewMass (holes R x) p (afterJoint q)) :=
  ⟨fun _ => Int.natCast_nonneg _,h.orbit_dvd z k,(h.joint_views z k).mass_symm⟩

end Frontier

end Xinghan.Plane
