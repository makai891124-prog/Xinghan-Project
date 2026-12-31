import RimProbeCutControl

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {a b c d i j : V} {L : V → V → Prop}

theorem singleError.reach {e : S × S} (z : CutSite R S e.1.val e.2.val)
    (k : e ∈ arcPorts R S) (g : cutMaxOn R S x)
    (p : singleError (asGraph z.simple) e.1.val e.2.val (shadeHue x y)) :
    cutMaxOn R S y ↔ ∀ i ∈ aroundPair R S e.1.val e.2.val, y e.1.val ≠ y i := by
  have h : x e.1.val = x e.2.val := congrArg Prod.fst p.2.1
  have d : y e.1.val = y e.2.val := congrArg Prod.snd p.2.1
  have r := (arcPorts.mem.mp k).1
  refine ⟨fun t _ a => cutMaxOn.opposite z r d t a,?_⟩
  intro u
  have s : shadeMix x y e.1.val = shadeMix x y e.2.val := by simp [shadeMix,h,d]
  have a := shadeTips.flat r z s
    (fun i l => cutMaxOn.bit _ _ _ _ (cutMaxOn.opposite z r h g l) (u i l))
  let X : S → Bool := fun i => x i
  let Y : S → Bool := fun i => y i
  let E := arcPorts R S
  have t : badShade E (shadeHue X Y) = 1 := by
    rw [←uncovered.bad]
    exact (congrArg Finset.card (singleError.restrict z.simple k p)).trans (Finset.card_singleton e)
  obtain ⟨c,b⟩ := arcPorts.full_bound z.simple z.drawn z.names z.port_size
  have w := c.loss b X Y
  rw [t] at w
  change 2 ≤ bitLoss E (S.card-2) (shadeMix X Y) at a
  have l : shadeCount E Y ≤ 2*(S.card-2) := c Y
  change shadeCount E Y = 2*(S.card-2)
  change bitLoss E (S.card-2) X + bitLoss E (S.card-2) Y + bitLoss E (S.card-2) (shadeMix X Y) = 2*1 at w
  unfold bitLoss at w a
  omega
end Frontier

end Xinghan.Plane
