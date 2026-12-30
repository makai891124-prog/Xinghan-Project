import RimProbeStarAlong

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {π ρ : Fin 5 → Hue → Hue} {i j k : Fin 5} {Z : Fin 5 → Prop}

def rotateLeg0 : Fin 5 → Hue → Hue :=
  let τ : Hue → Hue := (perm6 q1 q0 q2 q3 (palette q1 q0 q2 q3) ⟨rfl,rfl,rfl,rfl⟩)
  five_vals id id τ τ id

theorem SealedDisk.turn0 (z : SealedDisk E p T) :
    Across E p T (five_vals q1 q0 q2 q0 q3) (five_vals q1 q0 q2 q1 q3) rotateLeg0 := by
  refine z.across (i:=2) (j:=4) (k:=0)
    (perm6 q0 q1 q2 q3 (palette q0 q1 q2 q3) ⟨rfl,rfl,rfl,rfl⟩)
    (five_vals false false false true false) ?_ ⟨by decide,Or.inl ?_⟩ rfl rfl ?_ ?_
  · decide
  · funext r
    apply propext
    unfold inSide
    match r with
    | 0 | 1 | 2 | 3 | 4 => decide
  · decide
  decide

def rotateLeg1 : Fin 5 → Hue → Hue :=
  let τ : Hue → Hue := (perm6 q0 q2 q1 q3 (palette q0 q2 q1 q3) ⟨rfl,rfl,rfl,rfl⟩)
  five_vals id τ τ τ id

theorem SealedDisk.turn1 (z : SealedDisk E p T) :
    Across E p T (five_vals q1 q0 q2 q1 q3) (five_vals q1 q0 q1 q2 q3) rotateLeg1 := by
  refine z.across (i:=1) (j:=4) (k:=0)
    (perm6 q2 q1 q0 q3 (palette q2 q1 q0 q3) ⟨rfl,rfl,rfl,rfl⟩)
    (five_vals false false true true false) ?_ ⟨by decide,Or.inl ?_⟩ rfl rfl ?_ ?_
  · decide
  · funext r
    apply propext
    unfold inSide
    match r with
    | 0 | 1 | 2 | 3 | 4 => decide
  · decide
  decide


end Frontier

end Xinghan.Plane
