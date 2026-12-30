import RimProbeRightStar

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

def bothEnds (E : Finset (V × V)) (p : Fin 5 → V) (v : V) :=
  closedAt E (p 0) v ∧ closedAt E (p 1) v

def swapLast : Hue ≃ Hue :=
  perm6 q0 q1 q3 q2 (palette q0 q1 q3 q2) ⟨rfl,rfl,rfl,rfl⟩

theorem SealedDisk.left_route (z : SealedDisk E p T) :
    bothWays T p (closedAt E (p 0)) (five_vals q0 q1 q3 q1 q2) (five_vals q0 q1 q2 q3 q2) :=
  (z.left_gate.trans z.left_between).trans z.left_exit

theorem SealedDisk.right_route (z : SealedDisk E p T) :
    bothWays T p (closedAt E (p 1)) (five_vals q0 q1 q3 q2 q3) (five_vals q0 q1 q3 q0 q2) :=
  (z.right_gate.trans z.right_between).trans z.right_exit

/-- Five moves exchange the two names off the marked edge, while
    every vertex in the intersection of the closed stars stays fixed. -/
theorem SealedDisk.half_loop (z : SealedDisk E p T) :
    bothWays T p (bothEnds E p) (five_vals q0 q1 q2 q1 q3) (five_vals q0 q1 q3 q1 q2) := by
  have r := z.tint swapLast z.left_route
  have e : swapLast ∘ (five_vals q0 q1 q3 q1 q2) = (five_vals q0 q1 q2 q1 q3) := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
  have g : swapLast ∘ (five_vals q0 q1 q2 q3 q2) = (five_vals q0 q1 q3 q2 q3) := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
  rw [e,g] at r
  apply bothWays.trans (w₂ := (five_vals q0 q1 q3 q2 q3))
  · exact r.shrink (fun _ h => h.1)
  exact (z.right_gate.trans z.right_between).shrink (fun _ h => h.2)

end Frontier

end Xinghan.Plane
