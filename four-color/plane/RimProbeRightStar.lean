import RimProbeLeftStar

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

theorem SealedDisk.right_gate (z : SealedDisk E p T) :
    bothWays T p (closedAt E (p 1)) (five_vals q0 q1 q3 q2 q3)
      (five_vals q0 q1 q3 q2 q1) := by
  refine z.outside_trip (i:=0) (j:=3)
    (perm6 q2 q1 q3 q0 (palette q3 q1 q0 q2) ⟨rfl,rfl,rfl,rfl⟩) ?_ (by decide) (by decide) rfl ?_ <;> decide

theorem SealedDisk.right_between (z : SealedDisk E p T) :
    bothWays T p (closedAt E (p 1)) (five_vals q0 q1 q3 q2 q1)
      (five_vals q0 q1 q3 q1 q2) := by
  refine z.outside_trip (i:=0) (j:=2)
    (perm6 q2 q1 q0 q3 (palette q2 q1 q0 q3) ⟨rfl,rfl,rfl,rfl⟩) ?_ (by decide) (by decide) rfl ?_ <;> decide

theorem SealedDisk.right_exit (z : SealedDisk E p T) :
    bothWays T p (closedAt E (p 1)) (five_vals q0 q1 q3 q1 q2)
      (five_vals q0 q1 q3 q0 q2) := by
  refine z.inside_trip (i:=2) (j:=4)
    (perm6 q1 q0 q2 q3 (palette q1 q0 q2 q3) ⟨rfl,rfl,rfl,rfl⟩) ?_ (by decide) (by decide) rfl ?_ <;> decide


end Frontier

end Xinghan.Plane
