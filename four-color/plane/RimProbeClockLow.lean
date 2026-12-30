import RimProbeClockStable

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

variable [Fintype V] {B : ℕ → V → Hue}

theorem FullFan.low_fixed (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (c : closedWord (holes R x) p (afterJoint q) β)
    (m : (friends R S (p i)).card ≤ 6) (n : ℕ) (v : V) (u : v ≠ x)
    (e : R (p i) v) : B n v = B (n+10) v := by
  have a : v ∈ friends R S (p i) := friend_mem.mpr ⟨(z.names _ _ e).2,e⟩
  by_cases r : v ∈ fiveBase x p q i
  · rcases base_mem.mp r with rfl|rfl|rfl|rfl|rfl
    · exact (b.ten_rim _ _).2
    · exact (b.ten_rim _ _).2
    · exact (u rfl).elim
    · exact (b.ten_rim _ _).1
    exact (b.ten_rim _ _).1
  have s := Finset.card_lt_card (Finset.ssubset_iff_of_subset
    (base_in h z.toCriticalNet k i) |>.mpr ⟨v,a,r⟩)
  rw [base_card h z k i] at s
  obtain ⟨j,w⟩ := extra_point h z k s
  have l : (friends R S (p i)).card = 6 := Nat.le_antisymm m s
  rw [six_exact h z k l w,Finset.mem_insert] at a
  rw [a.resolve_right r]
  exact w.ten_fixed h z k d b c l n
end Frontier

end Xinghan.Plane
