import RimProbeForkReverse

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


lemma interiorCut.unique_cross (z : Neighbours R) (n : CoversNames R S)
    (k : interiorCut (arcPorts R S) r w = {e}) :
    uniqueCross R (fillBit r) (fillBit w) e.1.val e.2.val := by
  intro i j h a b m g
  obtain ⟨u,v⟩ := n _ _ h
  let s : S := ⟨i,u⟩
  let t : S := ⟨j,v⟩
  have f := a.symm.trans b
  have y : fillBit w i ≠ fillBit w j := fun q => g (m.trans q)
  change fillBit r s.val = fillBit r t.val at f
  change fillBit w s.val ≠ fillBit w t.val at y
  rw [fillBit.value,fillBit.value] at f y
  rcases arcPorts.covers z (e:=(s,t)) (recordDots.mem.mpr h) with l|l
  · have p : (s,t) = e := Finset.mem_singleton.mp (k ▸ interiorCut.mem.mpr ⟨l,f,y⟩)
    exact ⟨congrArg (fun l => l.1.val) p,congrArg (fun l => l.2.val) p⟩
  have p : (t,s) = e := Finset.mem_singleton.mp
    (k ▸ interiorCut.mem.mpr ⟨l,f.symm,Ne.symm y⟩)
  have q : j = e.1.val := congrArg (fun l => l.1.val) p
  exact (g (congrArg _ q.symm)).elim

theorem pairedLinks.join (z : Neighbours R) (n : CoversNames R S) (p : pairedLinks R S)
    (k : interiorCut (arcPorts R S) r w = {e})
    (l : r e.1 ≠ r u) (h : aroundPair R S e.1.val e.2.val = {u.val,v.val}) :
    joinedAcross R r e.1 u v := by
  have a := interiorCut.mem.mp (show e ∈ interiorCut (arcPorts R S) r w by simp [k])
  refine p.dual z n (arcPorts.mem.mp a.1).1 ?_ ?_ ?_ (interiorCut.unique_cross z n k) h
  · simpa only [fillBit.value] using! a.2.1
  · simpa only [fillBit.value] using! a.2.2
  simpa only [acrossBit,fillBit.value] using! l

end Frontier

end Xinghan.Plane
