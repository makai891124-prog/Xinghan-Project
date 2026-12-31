import RimProbeForkExact

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable {z : V → Bool} {e j : V × V}

def cutWall (E : Finset (V × V)) (z : V → Bool) :=
  E.filter fun e => z e.1 ≠ z e.2

lemma cutWall.mem : e ∈ cutWall E z ↔ e ∈ E ∧ z e.1 ≠ z e.2 := Finset.mem_filter

lemma cutWall.gap (E : Finset (V × V)) (x z : V → Bool) :
    shadeGap (cutWall E z) x = (interiorCut E x z).card := by
  simp only [shadeGap,cutWall,interiorCut,Finset.filter_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter]
  tauto

lemma cutWall.bit : ∀ a b c d : Bool,
    (if (a ^^ c) ≠ (b ^^ d) then 1 else 0) +
      (if c ≠ d then 1 else 0) =
    (if a ≠ b then 1 else 0) +
      2*(if a = b ∧ c ≠ d then 1 else 0 : ℕ) := by decide

/-- Change a whole side of any cut. -/
theorem cutWall.total (E : Finset (V × V)) (x z : V → Bool) :
    shadeCount E (shadeMix x z) + (cutWall E z).card =
      shadeCount E x + 2*(interiorCut E x z).card := by
  have q := Finset.sum_congr (s₁:=E) rfl
    (fun i _ => cutWall.bit (x i.1) (x i.2) (z i.1) (z i.2))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at q
  simpa only [Finset.sum_boole,Nat.cast_id,shadeCount,shadeMix,cutWall,interiorCut] using! q

end Frontier

end Xinghan.Plane
