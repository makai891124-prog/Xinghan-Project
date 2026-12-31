import RimProbeForkReach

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


def acrossBit (x : V → Bool) (a i : V) : Prop := x a ≠ x i

def branchBit (x : V → Bool) (a i : V) : Prop := x a = x i ∧ i ≠ a

/-- At an uncut edge, follow its own bit from b without visiting a. If the
    other two vertices are linked in the opposite bit, the only neighbour
    of a reached on the b side is b itself. -/
theorem branchBit.return_edge (z : AroundEdge R S a b)
    (e : R a b) (h : x a = x b) (l : c ≠ d)
    (k : c ∈ aroundPair R S a b) (g : d ∈ aroundPair R S a b)
    (f : acrossBit x a c)
    (p : connect (insideEdge R (acrossBit x a)) c d)
    (t : R a i) (r : reachBit R (branchBit x a) b i = true) : i = b := by
  obtain ⟨⟨_,ac⟩,bc⟩ := aroundPair.mem.mp k
  obtain ⟨⟨_,ad⟩,bd⟩ := aroundPair.mem.mp g
  have q : branchBit x a b := ⟨h,(z.simple.diff _ _ e).symm⟩
  by_contra y
  exact edge_barrier z e ac ad bc bd l t y f (reachBit.stay q r)
    (fun u => u rfl) (fun u => u h) (fun u => u.2 rfl)
    (fun _ m n => m n.1) p (reachBit.yes.mp r)

lemma branchBit.at_root (e : a ≠ b) (h : x a = x b) :
    reachBit R (branchBit x a) b a = false :=
  reachBit.off ⟨h,e.symm⟩ (fun u => u.2 rfl)

end Frontier

end Xinghan.Plane
