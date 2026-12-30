import RimProbeClockStep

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

def rests (x : V) (B : ℕ → V → Hue) (n : ℕ) :=
  fixedHue x (B n) (B (n+10)) q2

theorem dialRun.follows (b : dialRun T p y x β B) (n : ℕ) :
    (fixedHue x (B (n+1)) (B (n+1+10)) q1 ↔ rests x B n) ∧
    (fixedHue x (B n) (B (n+10)) q3 ↔ rests x B (n+1)) := by
  have w : n+1+10 = n+10+1 := by omega
  unfold rests
  rw [w]
  constructor
  · constructor
    · exact fun d v e => ((b n).2 v e).1.trans
        ((d v e).trans ((b (n+10)).2 v e).1.symm)
    exact fun d v e => ((b n).2 v e).1.symm.trans
      ((d v e).trans ((b (n+10)).2 v e).1)
  constructor
  · exact fun d v e => ((b n).2 v e).2.symm.trans
      ((d v e).trans ((b (n+10)).2 v e).2)
  exact fun d v e => ((b n).2 v e).2.trans
    ((d v e).trans ((b (n+10)).2 v e).2.symm)

variable [Fintype V]

theorem FullFan.guard_fixed (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (c : closedWord (holes R x) p (afterJoint q) β) (n : ℕ)
    (m : g ∈ timed (holes R x) p (afterJoint q) β (loopTick n))
    (a : sameAway x g (B n))
    (e : guarded (holes R x) p (afterJoint q) x g i c₀) :
    fixedHue x (B n) (B (n+10)) c₀ := by
  have u := h.joint_views z.toCriticalNet k
  obtain ⟨f,r,p,t⟩ := u.unchanged (u.closed_beat c _) m e
  rcases h.column z k d b n r with l|l
  · intro v w
    rw [← l v w,← a v w]
    exact t _ w
  exact (p (fun v w => (a v w).trans (l v w).symm)).elim

end Frontier

end Xinghan.Plane
