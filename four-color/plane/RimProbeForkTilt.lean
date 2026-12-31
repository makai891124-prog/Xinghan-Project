import RimProbeForkBalance

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {a b c d i j : V} {L : V → V → Prop}

variable {e : S × S} {r w : S → Bool} {u v : S}

variable {P Q : V → Prop}


theorem CutSite.tilt (z : CutSite R S e.1.val e.2.val)
    (g : r ∈ shadeSet (arcPorts R S) (S.card-2))
    (t : cutRepair (arcPorts R S) r e)
    (k : aroundPair R S e.1.val e.2.val = {u.val,v.val}) :
    tilted (arcPorts R S) (S.card-2) r e ↔ joinedAcross R r e.1 u v := by
  refine ⟨fun h => Classical.byContradiction (fun f => h (z.quarter g t k f)),?_⟩
  intro f
  have d : 0 < (fixedRows (arcPorts R S) r).card := by
    obtain ⟨q,h⟩ := t
    rw [←missedOnly.card (missedOnly.mem.mpr h)]
    exact Finset.card_pos.mpr ⟨q,missedOnly.mem.mpr h⟩
  have s := z.other g t k f
  unfold tilted
  omega

theorem CutSite.finish (z : CutSite R S e.1.val e.2.val)
    (g : r ∈ shadeSet (arcPorts R S) (S.card-2))
    (t : cutRepair (arcPorts R S) r e)
    (h : tilted (arcPorts R S) (S.card-2) r e) :
    ∃ y, edgeLegal (arcPorts R S) (shadeHue r y) := by
  obtain ⟨c,d,k,l⟩ := Finset.card_eq_two.mp (show (aroundPair R S e.1.val e.2.val).card = 2 from z.common)
  have m : c ∈ aroundPair R S e.1.val e.2.val := by simp [l]
  have n : d ∈ aroundPair R S e.1.val e.2.val := by simp [l]
  let u : S := ⟨c,(aroundPair.mem.mp m).1.1⟩
  let v : S := ⟨d,(aroundPair.mem.mp n).1.1⟩
  have q := (z.tilt (u:=u) (v:=v) g t l).mp h
  refine t.across z.toAroundEdge k m n ?_ q
  change fillBit r e.1.val ≠ fillBit r u.val
  rw [fillBit.value,fillBit.value]
  exact z.different g t m

end Frontier

end Xinghan.Plane
