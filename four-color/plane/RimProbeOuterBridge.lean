import RimProbeOuterFive

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable [NeZero n] {K S : Finset V} {v w y : V} {q : Fin n → V}

/-- With exactly five neighbours, consecutive outside vertices share an edge. -/
theorem outer_bridge [Fintype V] (h : FullFan R x u) (d : 3 ≤ n) (z : MaximalNet R S)
    (g : ∀ i, outerVertex R x u i (q i)) (a : (friends R S (u i)).card = 5) :
    R (q i) (q (i+1)) := by
  obtain ⟨v,t,k⟩ := z.other (g i).1.2 (u (i-1))
  rcases outer_five h d z g a t.1 with r|r|r|r|r
  · exact (z.simple.diff _ _ t.2 r.symm).elim
  · exact r ▸ t.2
  · exact ((g i).outside h d z.toCriticalNet (r ▸ z.simple.back _ _ t.2)).elim
  · exact (k r).elim
  have w := (g i).ends h d z (show R (u (i+1)) (q i) from r ▸ z.simple.back _ _ t.2)
  rcases w with b|b
  · exact (ring_distinct d i b.symm).elim
  exact (z.simple.diff _ _ (h.forward d i) (congrArg u b.symm)).elim

end Frontier

end Xinghan.Plane
