import RimProbeEvenProbe

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Fin.CommRing Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {r w : S → Bool} {e : S × S} {i j : D}

def FlatPrint.slack (p : FlatPrint R S G k) (r : S → Bool) (i : D) : ℤ :=
  p.score r i + p.score r (G.node i) + p.score r (G.node (G.node i)) - 1

lemma FlatPrint.slack_nn (p : FlatPrint R S G k) (h : G.Cubic) (r : S → Bool) (i : D) :
    0 ≤ p.slack r i := by
  have f := p.back (G.node (G.node i))
  rw [(G.cubicP.mp h i (Set.mem_univ i)).1] at f
  apply sub_nonneg.mpr
  unfold FlatPrint.score FlatPrint.mask
  rw [p.back,p.back,f]
  exact flatMark.nonempty _ _ _

lemma FlatPrint.slack_zero (p : FlatPrint R S G k)
    (d : (arcPorts R S).card + 6 = 3 * Fintype.card ↥S)
    (g : maximalBits (arcPorts R S) (S.card-2) r) :
    ∑ i, p.slack r i = 0 := by
  have a := shadeCount.both (arcPorts R S) r
  have f := p.size
  rw [Fintype.card_coe] at d
  unfold maximalBits at g
  have v := node_sum G (fun i => p.score r (G.node i))
  simp only [FlatPrint.slack,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    v,node_sum G (p.score r),p.count,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  omega

end Frontier

end Xinghan.Plane
