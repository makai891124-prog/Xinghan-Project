import RimProbeEvenTwice

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Fin.CommRing Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {r w : S → Bool} {e : S × S} {i j : D}

def cardBit (b : Bool) : Bit := if b then 1 else 0

lemma cardBit.diff : ∀ a b, cardBit a + cardBit b = if a ≠ b then 1 else 0 := by decide

lemma cardBit.one : ∀ t : Bit, cardBit (decide (t = 1)) = t := by decide

lemma FlatPrint.cut (p : FlatPrint R S G k) (w : S → Bool) :
    (∑ i, cardBit (w (p.tag i))) = (shadeCount (arcPorts R S) w : Bit) := by
  have l := p.both (fun e => cardBit (w e.1))
  change (∑ i, cardBit (w (p.tag i))) =
    ∑ e ∈ arcPorts R S, (cardBit (w e.1) + cardBit (w e.2)) at l
  simpa only [cardBit.diff,Finset.sum_boole,shadeCount] using! l

lemma FlatPrint.parity (p : FlatPrint R S G k) (w : S → Bool) :
    (∑ i, cardBit (w (p.tag i))) = 0 ↔ Even (shadeCount (arcPorts R S) w) := by
  rw [p.cut,Nat.even_iff,Fin.ext_iff,Fin.val_natCast]
  rfl

end Frontier

end Xinghan.Plane
