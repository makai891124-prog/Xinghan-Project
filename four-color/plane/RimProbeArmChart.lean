import RimProbeArmGlue

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K I : Type} [CommRing K] [IsDomain K]
variable {s : I → I}

def pegMark (d : ℕ) : Belt I → ℕ
  | .inl false => 3
  | .inl true => d
  | .inr _ => 0

def sideMark (d : ℕ) : Patched (Belt I) I → ℕ :=
  Sum.elim (pegMark d) (fun a => atSide a.2)

def beltChart : ((Hue × Hue) × (I → Hue × Hue × Hue)) ≃ (Belt I → Hue) where
  toFun t := Sum.elim (fun b => cond b t.1.2 t.1.1)
    (fun a => threeDarts (t.2 a.1).1 (t.2 a.1).2.1 (t.2 a.1).2.2 a.2)
  invFun a := ((a northPeg,a southPeg),fun i => (a (upperPeg i),a (leftPeg i),a (rightPeg i)))
  left_inv _ := rfl
  right_inv a := by
    funext v
    rcases v with b | ⟨i,j⟩
    · cases b <;> rfl
    revert j
    apply tile_three
    exact ⟨rfl,rfl,rfl⟩

variable [Fintype I]

omit [IsDomain K] in
lemma pegMark.spots (b : Hue ≃ K) (f : Belt I → Hue) (d : ℕ) :
    spotReading (pegMark d) b f = b (f northPeg) ^ 3 * b (f southPeg) ^ d := by
  unfold spotReading
  rw [Fintype.prod_sum_type]
  rw [show (Finset.univ : Finset Bool) = {false,true} by decide]
  simp [pegMark,northPeg,southPeg]
end Frontier

end Xinghan.Plane
