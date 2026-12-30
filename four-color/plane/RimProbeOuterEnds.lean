import RimProbeOuterRing

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable [NeZero n] {K S : Finset V} {v w y : V} {q : Fin n → V}

lemma outerVertex.separate (g : outerVertex R x u i v)
    (h : FullFan R x u) (d : 3 ≤ n) (z : CriticalNet R S) (j : Fin n) : v ≠ u j :=
  fun e => g.outside h d z (e.symm ▸ h.spoke j)

variable [Fintype V]

lemma outerVertex.ends (a : outerVertex R x u i v)
    (h : FullFan R x u) (d : 3 ≤ n) (z : MaximalNet R S) (e : R (u j) v) :
    j = i-1 ∨ j = i := by
  by_contra no
  obtain ⟨l,m⟩ := not_or.mp no
  have w := z.no_empty_square a.2.symm (a.outside h d z.toCriticalNet)
    (h.spoke j) (h.spoke (i-1)) e a.1.1 (h.inj.ne l)
  have r := z.no_empty_square a.2.symm (a.outside h d z.toCriticalNet)
    (h.spoke j) (h.spoke i) e a.1.2 (h.inj.ne m)
  exact no_mutual_edge z.toCriticalNet (h.spoke j)
    ⟨h.spoke _,w⟩ ⟨h.spoke _,r⟩ (h.backward d i)

lemma outer_injective (h : FullFan R x u) (d : 3 ≤ n) (z : MaximalNet R S)
    (g : ∀ i, outerVertex R x u i (q i)) : Injective q := by
  intro i j t
  have r := (g j).ends h d z (t ▸ (g i).1.2 : R (u i) (q j))
  have a := (g j).ends h d z (t ▸ (g i).1.1 : R (u (i-1)) (q j))
  rcases r with r|r
  · rcases a with p|p
    · exact (by simpa only [sub_add_cancel] using congrArg (fun y : Fin n => y+1) p)
    have y : j = i+1 := by rw [r,sub_add_cancel]
    exact (ring_distinct d i (p.trans y)).elim
  exact r

end Frontier

end Xinghan.Plane
