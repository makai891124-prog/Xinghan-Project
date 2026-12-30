import RimProbeClockLow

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

lemma FullFan.five_opposite (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (c : closedWord (holes R x) p (afterJoint q) β) (n : ℕ) :
    rests x B (n+5) ↔ ¬ rests x B n := by
  have u := h.rests_alternate z k d b c
  rw [u (n+4),u (n+3),u (n+2),u (n+1),u n,not_not,not_not]

omit [Fintype V] in
lemma nonrest_index (s : Fin 5) :
    ∃ n, tickAt (loopTick (n+1)) = s ∧ tickAt (loopTick (n+1+5)) = s := by
  match s with
  | 0 => exact ⟨4,rfl,rfl⟩
  | 1 => exact ⟨2,rfl,rfl⟩
  | 2 => exact ⟨0,rfl,rfl⟩
  | 3 => exact ⟨3,rfl,rfl⟩
  | 4 => exact ⟨1,rfl,rfl⟩

theorem FullFan.changes_at (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (c : closedWord (holes R x) p (afterJoint q) β) (s : Fin 5) :
    ∃ n, tickAt (loopTick (n+1)) = s ∧ ¬ rests x B (n+1) := by
  obtain ⟨n,a,w⟩ := nonrest_index s
  by_cases d' : rests x B (n+1)
  · exact ⟨n+5,w,fun r => (h.five_opposite z k d b c (n+1)).mp r d'⟩
  exact ⟨n,a,d'⟩
end Frontier

end Xinghan.Plane
