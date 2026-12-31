import RimProbeForkOne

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


theorem cutRepair.across (z : AroundEdge R S e.1.val e.2.val)
    (t : cutRepair (arcPorts R S) r e)
    (l : c ≠ d) (m : c ∈ aroundPair R S e.1.val e.2.val)
    (n : d ∈ aroundPair R S e.1.val e.2.val)
    (f : acrossBit (fillBit r) e.1.val c)
    (p : connect (insideEdge R (acrossBit (fillBit r) e.1.val)) c d) :
    ∃ y, edgeLegal (arcPorts R S) (shadeHue r y) :=
  t.finish.mpr (branchBit.one z t.sits.1 t.sits.2 l m n f p)

def flankRow (R : V → V → Prop) (r : S → Bool) (a u i : S) : Bool :=
  reachBit R (acrossBit (fillBit r) a.val) u.val i.val

theorem flankRow.fixed (z : Neighbours R) {a : S} (l : r a ≠ r u) :
    flankRow R r a u ∈ fixedRows (arcPorts R S) r := by
  apply fixedRows.mem.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e t
  obtain ⟨k,f,g⟩ := interiorCut.mem.mp t
  apply g
  exact reachBit.same z (arcPorts.mem.mp k).1
    (by simp [acrossBit,fillBit.value,f]) (by simp [acrossBit,fillBit.value,l])

end Frontier

end Xinghan.Plane
