import RimProbeCutFull

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {a b c d i j : V} {L : V → V → Prop}

variable {e : S × S} {r w : S → Bool} {u v : S}

theorem hingeSlice.best (z : CutSite R S e.1.val e.2.val)
    (g : r ∈ shadeSet (arcPorts R S) (S.card-2))
    (p : e ∈ arcPorts R S)
    (k : aroundPair R S e.1.val e.2.val = {u.val,v.val}) :
    topPair (arcPorts R S) (S.card-2) r e =
      hingeSlice (arcPorts R S) r e u v (true,true) := by
  have b : cutMaxOn R S (fillBit r) := by
    rw [cutMaxOn,fillBit.on]; exact shadeSet.mem.mp g
  ext w
  rw [topPair.mem,hingeSlice,Finset.mem_filter,missedOnly.mem,and_comm]
  apply and_congr_right
  intro h
  have q := uncovered.lift z.simple z.names h
  have a := singleError.reach z p b q
  rw [cutMaxOn,fillBit.on] at a
  rw [shadeSet.mem,a]
  change (∀ i ∈ aroundPair R S e.1.val e.2.val, fillBit w e.1.val ≠ fillBit w i) ↔
    (w e.1 ^^ w u,w e.1 ^^ w v) = ((true,true):Hue)
  rw [k,hingeBits.top]
  simp [fillBit.value]
end Frontier

end Xinghan.Plane
