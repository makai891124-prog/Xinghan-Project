import RimProbeForkSplit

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


/-- A path entirely in the opposite field gives a cut consisting precisely
    of the chosen error edge, without any global minimality hypothesis. -/
theorem branchBit.one (z : AroundEdge R S e.1.val e.2.val)
    (k : e ∈ arcPorts R S) (h : r e.1 = r e.2)
    (l : c ≠ d) (m : c ∈ aroundPair R S e.1.val e.2.val)
    (n : d ∈ aroundPair R S e.1.val e.2.val)
    (f : acrossBit (fillBit r) e.1.val c)
    (p : connect (insideEdge R (acrossBit (fillBit r) e.1.val)) c d) :
    ∃ t, interiorCut (arcPorts R S) r t = {e} := by
  let x := fillBit r
  have a := (arcPorts.mem.mp k).1
  have b : x e.1.val = x e.2.val := by simp [x,fillBit.value,h]
  let w := reachBit R (branchBit x e.1.val) e.2.val
  refine ⟨fun i => w i.val,?_⟩
  ext i
  rw [interiorCut.mem, Finset.mem_singleton]
  constructor
  · rintro ⟨g,j,o⟩
    have y : x i.1.val = x i.2.val := by simp [x,fillBit.value,j]
    rcases branchBit.split z a b (fun _ l₁ l₂ => branchBit.return_edge z a b l m n f p l₁ l₂) (arcPorts.mem.mp g).1 y o with t|t
    · exact Prod.ext (Subtype.ext t.1) (Subtype.ext t.2)
    have v : i = e.swap := Prod.ext (Subtype.ext t.1) (Subtype.ext t.2)
    exact (arcPorts.single _ _ _ k (v ▸ g)).elim
  rintro rfl
  refine ⟨k,h,?_⟩
  unfold w
  rw [branchBit.at_root (z.simple.diff _ _ a) b,reachBit.start]
  decide

end Frontier

end Xinghan.Plane
