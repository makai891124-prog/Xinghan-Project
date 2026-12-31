import RimProbeCutCollapse

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {a b c d i j : V} {L : V → V → Prop}

lemma shadeTips.size (g : Neighbours R) (S : Finset V) (x : V → Bool) :
    2 * shadeCount (arcPorts R S) (fun i => x i) = edgeEnds (crossOnly R x) S := by
  have p : arcPorts (crossOnly R x) S =
      (arcPorts R S).filter (fun i => x i.1 ≠ x i.2) := by
    ext i
    simp only [arcPorts.mem,crossOnly,Finset.mem_filter]
    tauto
  rw [←arcPorts.size (cross_simple g x),p]
  rfl

theorem shadeTips.loss (z : CutSite R S a b) (e : R a b) (h : x a = x b) :
    2 ≤ bitLoss (arcPorts R S) (S.card-2) (fun v => x v) + (shadeTips R S x a b).card := by
  have d := z.large
  have l := Finset.card_erase_add_one (z.names _ _ e).1
  have k := shadeTips.contract z e h
  have p : Neighbours (contractAt R a b) := quotient_undirected z.simple _
  have t : Drawn (contractAt R a b) := collapse_edge z.drawn e (z.simple.diff _ _ e)
  have w := no_three_planar (cross_simple p x) (fewer_edges t fun _ _ d => d.1)
    (S:=S.erase a) (fun _ _ d => z.names_after e _ _ d.1) (by omega)
    (cross_no_three _ _)
  rw [←shadeTips.size z.simple] at k
  unfold bitLoss
  omega
end Frontier

end Xinghan.Plane
