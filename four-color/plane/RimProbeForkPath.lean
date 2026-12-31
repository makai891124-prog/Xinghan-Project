import RimProbeForkSides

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


theorem farShore.unique (z : Neighbours R) (l : acrossBit x a c)
    (q : uniqueCross R x y a b)
    (h : aroundPair R S a b = {c,d})
    (g : ¬ connect (insideEdge R (acrossBit x a)) c d)
    (i : V) (o : i ∈ nearShore S x y a) (j : V) (p : j ∈ farShore R S x a c)
    (k : V) (u : k ∈ S \ (nearShore S x y a ∪ farShore R S x a c))
    (r : R i j) (s : R j k) (t : R i k) :
    i = a ∧ j = c ∧ k = b := by
  have m := (nearShore.mem.mp o).2
  have f := farShore.boundary l p u s
  obtain ⟨qi,qk⟩ := q i k t m.1 f.1 m.2 f.2
  subst i
  subst k
  obtain ⟨v,w⟩ := farShore.mem.mp p
  have n : j ∈ aroundPair R S a b := aroundPair.mem.mpr ⟨⟨v,r⟩,z.back _ _ s⟩
  rw [h,Finset.mem_insert,Finset.mem_singleton] at n
  exact ⟨rfl,n.resolve_right (fun t => g (t ▸ reachBit.yes.mp w)),rfl⟩

end Frontier

end Xinghan.Plane
