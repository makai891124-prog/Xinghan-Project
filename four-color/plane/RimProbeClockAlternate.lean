import RimProbeClockRest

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

theorem FullFan.rests_one (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (c : closedWord (holes R x) p (afterJoint q) β) (n : ℕ) :
    rests x B n ∨ rests x B (n+1) := by
  obtain ⟨g,r,a,s⟩ := h.guarded_step z.toCriticalNet k (b n).1
  rw [← tick_succ] at r
  rcases s with ⟨i,e⟩|⟨i,e⟩
  · exact .inr ((b.follows n).2.mp
      (h.guard_fixed z k d b c n (b n).1 (fun _ _ => rfl) e))
  exact .inl ((b.follows n).1.mp
    (h.guard_fixed z k d b c (n+1) r (h.force_move z k d b n r a) e))

theorem FullFan.rests_alternate (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (c : closedWord (holes R x) p (afterJoint q) β) (n : ℕ) :
    rests x B (n+1) ↔ ¬ rests x B n := by
  constructor
  · intro e a
    apply h.no_ten_offset z b (n+1)
    intro v w
    exact ⟨((b.follows n).1.mpr a v w).symm,(e v w).symm⟩
  exact (h.rests_one z k d b c n).resolve_left

theorem FullFan.same_sides (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (c : closedWord (holes R x) p (afterJoint q) β) (n : ℕ) :
    (fixedHue x (B (n+1)) (B (n+1+10)) q1 ↔ ¬ rests x B (n+1)) ∧
    (fixedHue x (B n) (B (n+10)) q3 ↔ ¬ rests x B n) := by
  rw [(b.follows n).1,(b.follows n).2,h.rests_alternate z k d b c n,not_not]
  exact ⟨Iff.rfl,Iff.rfl⟩
end Frontier

end Xinghan.Plane
