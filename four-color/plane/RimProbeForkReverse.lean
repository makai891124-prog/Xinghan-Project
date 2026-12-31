import RimProbeForkPath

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


variable {A B C D : Finset V}


/-- A parity argument in the complex of triangles. It needs paired links,
    but no embedding or assumption of minimality. -/
theorem pairedLinks.dual (z : Neighbours R) (n : CoversNames R S) (p : pairedLinks R S)
    (e : R a b) (w : x a = x b) (v : y a ≠ y b) (l : acrossBit x a c)
    (q : uniqueCross R x y a b) (h : aroundPair R S a b = {c,d}) :
    connect (insideEdge R (acrossBit x a)) c d := by
  by_contra g
  have m : c ∈ aroundPair R S a b := by simp [h]
  obtain ⟨⟨cn,ac⟩,bc⟩ := aroundPair.mem.mp m
  obtain ⟨an,bn⟩ := n _ _ e
  have u : a ∈ nearShore S x y a := nearShore.mem.mpr ⟨an,rfl,rfl⟩
  have r : c ∈ farShore R S x a c := farShore.mem.mpr ⟨cn,reachBit.start _ _ _⟩
  have t : b ∈ S \ (nearShore S x y a ∪ farShore R S x a c) := by
    apply Finset.mem_sdiff.mpr
    refine ⟨bn,?_⟩
    intro j
    rcases Finset.mem_union.mp j with k|k
    · exact v (nearShore.mem.mp k).2.2
    exact reachBit.stay l (farShore.mem.mp k).2 w
  have o := triMass.single u r t ⟨ac,z.back _ _ bc,e⟩ (farShore.unique z l q h g)
  have f := triMass.outside z p (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) (nearShore.apart (R:=R) (S:=S) y l)
  exact zero_ne_one (f.symm.trans o)

end Frontier

end Xinghan.Plane
