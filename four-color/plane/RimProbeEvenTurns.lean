import RimProbeEvenMatch

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Fin.CommRing Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {r w : S → Bool} {e : S × S} {i j : D}

theorem FlatPrint.perfect (p : FlatPrint R S G k) (h : G.Cubic)
    (d : (arcPorts R S).card + 6 = 3 * Fintype.card ↥S)
    (g : maximalBits (arcPorts R S) (S.card-2) r) :
    Pairing.Perfect G (p.mask r) := by
  refine ⟨p.bond r,?_⟩
  intro i
  have t := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => p.slack_nn h r i)).mp
    (p.slack_zero d g) i (Finset.mem_univ _)
  exact flatMark.one _ _ _ (sub_eq_zero.mp t)

theorem FlatPrint.cover (p : FlatPrint R S G k) (h : G.PlainCubic)
    (d : (arcPorts R S).card + 6 = 3 * Fintype.card ↥S)
    (g : maximalBits (arcPorts R S) (S.card-2) r) (a : allEven (arcPorts R S) r) :
    ∃ H, Pairing.Cover G (p.mask r) H :=
  (Pairing.fixed_iff h.plain p.draw.planar (p.perfect h.cubic d g)).mpr (p.quiet a)

end Frontier

end Xinghan.Plane
