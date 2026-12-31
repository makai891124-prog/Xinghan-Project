import RimProbeCutMiss

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

lemma fuse.pair {a b i j : V} (k : i ≠ j) (g : fuse a b i = fuse a b j) :
    (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  unfold fuse at g
  split_ifs at g with u v <;> grind

lemma arcPorts.identical {a e : S × S} (h : Neighbours R)
    (d : e ∈ arcPorts R S) (q : a ∈ arcPorts R S)
    (k : fuse e.1.val e.2.val a.1.val = fuse e.1.val e.2.val a.2.val) : a = e := by
  rcases fuse.pair (h.diff _ _ (arcPorts.mem.mp q).1) k with r|r
  · exact Prod.ext (Subtype.ext r.1) (Subtype.ext r.2)
  have y : a = e.swap := Prod.ext (Subtype.ext r.1) (Subtype.ext r.2)
  exact (arcPorts.single _ _ _ d (y ▸ q)).elim

theorem CriticalNet.one_bad (z : CriticalNet R S) {e : S × S} (d : e ∈ arcPorts R S) :
    ∃ x y, uncovered (arcPorts R S) x y = {e} := by
  obtain ⟨a,w⟩ := contraction_paint z (arcPorts.mem.mp d).1
  let f : S → Hue := fun i => a (fuse e.1.val e.2.val i.val)
  refine ⟨fun i => (f i).1,fun i => (f i).2,?_⟩
  ext j
  rw [uncovered.mem,Finset.mem_singleton]
  rw [← Prod.ext_iff]
  constructor
  · rintro ⟨u,v⟩
    apply arcPorts.identical z.simple d u
    by_contra t
    exact w ⟨t,j.1.val,j.2.val,(arcPorts.mem.mp u).1,rfl,rfl⟩ v
  rintro rfl
  exact ⟨d,by simp [f,fuse_here,fuse_there]⟩
end Frontier

end Xinghan.Plane
