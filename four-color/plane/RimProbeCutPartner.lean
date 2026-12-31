import RimProbeCutReach

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {a b c d i j : V} {L : V → V → Prop}

theorem MaximalNet.two_cuts [Fintype V] (z : MaximalNet R S)
    {e : S × S} (k : e ∈ arcPorts R S) {r : S → Bool}
    (u : r ∈ shadeSet (arcPorts R S) (S.card-2))
    (t : cutRepair (arcPorts R S) r e) :
    ∃ s ∈ shadeSet (arcPorts R S) (S.card-2), uncovered (arcPorts R S) r s = {e} := by
  obtain ⟨w,l⟩ := t
  have q := uncovered.lift z.simple z.names l
  have g : cutMaxOn R S (fillBit r) := by
    rw [cutMaxOn,fillBit.on]
    exact shadeSet.mem.mp u
  obtain ⟨c,d,m,h⟩ := aroundPair.two z (arcPorts.mem.mp k).1
  obtain ⟨y,a,b,o,n⟩ := singleError.control z g q m h (!(w e.1)) (!(w e.1))
  have v : cutMaxOn R S y := by
    apply (singleError.reach (z.site (arcPorts.mem.mp k).1) k g a).mpr
    intro i l
    rw [h] at l
    simp only [Finset.mem_insert,Finset.mem_singleton] at l
    rw [b,fillBit.value]
    rcases l with rfl|rfl
    · rw [o];simp
    rw [n];simp
  refine ⟨fun i => y i,shadeSet.mem.mpr v,?_⟩
  have f := singleError.restrict z.simple k a
  rw [fillBit.on] at f
  exact f
end Frontier

end Xinghan.Plane
