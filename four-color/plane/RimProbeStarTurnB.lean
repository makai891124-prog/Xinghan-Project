import RimProbeStarTurnA

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {π ρ : Fin 5 → Hue → Hue} {i j k : Fin 5} {Z : Fin 5 → Prop}

def rotateLeg2 : Fin 5 → Hue → Hue :=
  let τ : Hue → Hue := (perm6 q0 q3 q2 q1 (palette q0 q3 q2 q1) ⟨rfl,rfl,rfl,rfl⟩)
  five_vals id τ τ id id

theorem SealedDisk.turn2 (z : SealedDisk E p T) :
    Across E p T (five_vals q1 q0 q1 q2 q3) (five_vals q1 q0 q3 q2 q3) rotateLeg2 := by
  refine z.across (i:=1) (j:=3) (k:=0)
    (perm6 q2 q0 q3 q1 (palette q1 q3 q0 q2) ⟨rfl,rfl,rfl,rfl⟩)
    (five_vals false false true false false) ?_ ⟨by decide,Or.inl ?_⟩ rfl rfl ?_ ?_
  · decide
  · funext r
    apply propext
    unfold inSide
    match r with
    | 0 | 1 | 2 | 3 | 4 => decide
  · decide
  decide

def rotateLeg3 : Fin 5 → Hue → Hue :=
  let τ : Hue → Hue := (perm6 q3 q1 q2 q0 (palette q3 q1 q2 q0) ⟨rfl,rfl,rfl,rfl⟩)
  five_vals id id id τ τ

theorem SealedDisk.turn3 (z : SealedDisk E p T) :
    Across E p T (five_vals q1 q0 q3 q2 q3) (five_vals q1 q0 q3 q2 q0) rotateLeg3 := by
  refine z.across (i:=0) (j:=3) (k:=1)
    (perm6 q1 q2 q3 q0 (palette q3 q0 q1 q2) ⟨rfl,rfl,rfl,rfl⟩)
    (five_vals false false false false true) ?_ ⟨by decide,Or.inr ?_⟩ rfl rfl ?_ ?_
  · decide
  · funext r
    apply propext
    unfold farSide
    match r with
    | 0 | 1 | 2 | 3 | 4 => decide
  · decide
  decide

def rotateLeg4 : Fin 5 → Hue → Hue :=
  let τ : Hue → Hue := (perm6 q2 q1 q0 q3 (palette q2 q1 q0 q3) ⟨rfl,rfl,rfl,rfl⟩)
  five_vals id id τ τ τ

theorem SealedDisk.turn4 (z : SealedDisk E p T) :
    Across E p T (five_vals q1 q0 q3 q2 q0) (five_vals q1 q0 q3 q0 q2) rotateLeg4 := by
  refine z.across (i:=0) (j:=2) (k:=1)
    (perm6 q1 q2 q0 q3 (palette q2 q0 q1 q3) ⟨rfl,rfl,rfl,rfl⟩)
    (five_vals false false false true true) ?_ ⟨by decide,Or.inr ?_⟩ rfl rfl ?_ ?_
  · decide
  · funext r
    apply propext
    unfold farSide
    match r with
    | 0 | 1 | 2 | 3 | 4 => decide
  · decide
  decide


end Frontier

end Xinghan.Plane
