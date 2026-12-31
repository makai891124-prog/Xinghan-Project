import RimProbeForkBridge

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


/-- The exact ratio test for a fixed first field admitting a single error.
    Both conditions are ordinary local and incidence assumptions. -/
theorem CutSite.exact_test (z : CutSite R S e.1.val e.2.val) (p : pairedLinks R S)
    (g : r ∈ shadeSet (arcPorts R S) (S.card-2))
    (t : cutRepair (arcPorts R S) r e) :
    tilted (arcPorts R S) (S.card-2) r e ↔
      ∃ y, edgeLegal (arcPorts R S) (shadeHue r y) := by
  refine ⟨z.finish g t,?_⟩
  intro l
  obtain ⟨x,a⟩ := t.finish.mp l
  obtain ⟨c,d,_,k⟩ := Finset.card_eq_two.mp (show (aroundPair R S e.1.val e.2.val).card = 2 from z.common)
  have m : c ∈ aroundPair R S e.1.val e.2.val := by simp [k]
  have n : d ∈ aroundPair R S e.1.val e.2.val := by simp [k]
  let u : S := ⟨c,(aroundPair.mem.mp m).1.1⟩
  let v : S := ⟨d,(aroundPair.mem.mp n).1.1⟩
  exact (z.tilt (u:=u) (v:=v) g t k).mpr
    (p.join z.simple z.names a (z.different (u:=u) g t m) k)

theorem CutSite.consistent {j : S × S} (z : CutSite R S e.1.val e.2.val)
    (o : CutSite R S j.1.val j.2.val) (p : pairedLinks R S)
    (g : r ∈ shadeSet (arcPorts R S) (S.card-2))
    (t : cutRepair (arcPorts R S) r e) (s : cutRepair (arcPorts R S) r j) :
    tilted (arcPorts R S) (S.card-2) r e ↔ tilted (arcPorts R S) (S.card-2) r j :=
  (z.exact_test p g t).trans (o.exact_test p g s).symm

end Frontier

end Xinghan.Plane
