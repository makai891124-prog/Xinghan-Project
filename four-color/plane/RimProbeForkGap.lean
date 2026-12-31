import RimProbeForkFree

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


lemma CutSite.different (z : CutSite R S e.1.val e.2.val)
    (g : r ∈ shadeSet (arcPorts R S) (S.card-2))
    (t : cutRepair (arcPorts R S) r e)
    (m : u.val ∈ aroundPair R S e.1.val e.2.val) : r e.1 ≠ r u := by
  have a : cutMaxOn R S (fillBit r) := by
    rw [cutMaxOn,fillBit.on]; exact shadeSet.mem.mp g
  have b : fillBit r e.1.val = fillBit r e.2.val := by
    simp [fillBit.value,t.sits.2]
  simpa only [fillBit.value] using cutMaxOn.opposite z (arcPorts.mem.mp t.sits.1).1 b a m

theorem CutSite.quarter (z : CutSite R S e.1.val e.2.val)
    (g : r ∈ shadeSet (arcPorts R S) (S.card-2))
    (t : cutRepair (arcPorts R S) r e)
    (k : aroundPair R S e.1.val e.2.val = {u.val,v.val})
    (f : ¬ joinedAcross R r e.1 u v) :
    (fixedRows (arcPorts R S) r).card =
      4 * (topPair (arcPorts R S) (S.card-2) r e).card := by
  have d := hingeSlice.unlinked z.simple t
    (z.different (u:=u) g t (by simp [k])) (z.different (u:=v) g t (by simp [k])) f
  have p := t.sits.1
  obtain ⟨w,h⟩ := t
  rw [←missedOnly.card (missedOnly.mem.mpr h),hingeSlice.best (u:=u) (v:=v) z g p k]
  exact hingeSlice.four d _

end Frontier

end Xinghan.Plane
