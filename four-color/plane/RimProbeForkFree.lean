import RimProbeForkToggle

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


/-- Independent flank switches yield all four relative signs for the same error. -/
theorem hingeSlice.unlinked (z : Neighbours R) (t : cutRepair (arcPorts R S) r e)
    (l : r e.1 ≠ r u) (k : r e.1 ≠ r v)
    (f : ¬ joinedAcross R r e.1 u v) (s : Hue) :
    (hingeSlice (arcPorts R S) r e u v s).Nonempty := by
  obtain ⟨y,h⟩ := t
  obtain ⟨p,i,b,c,_⟩ := missedOnly.flank z (missedOnly.mem.mpr h) l f (y e.1 ^^ s.1)
  obtain ⟨q,j,d,g,a⟩ := missedOnly.flank z i k
    (fun l => f (joinedAcross.back z l)) (y e.1 ^^ s.2)
  refine ⟨q,Finset.mem_filter.mpr ⟨j,?_⟩⟩
  rw [hingeBits,a,c,g]
  exact Prod.ext (hingeBits.hit _ _ _ (d.trans b)) (hingeBits.hit _ _ _ (d.trans b))

end Frontier

end Xinghan.Plane
