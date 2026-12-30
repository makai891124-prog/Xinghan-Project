import RimProbeArmFloor

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin

def leastMark {V : Type} [Fintype V] (E : Finset (V × V)) (d : ℕ) : Prop :=
  (∃ m, tipCount E.toList m % 2 = 1 ∧ (∑ v, m v) = d ∧ ∀ v, m v ≤ 3) ∧
  ∀ m, tipCount E.toList m % 2 = 1 → d ≤ (∑ v, m v)

theorem aroundBelt.minimum (n : ℕ) :
    leastMark (aroundBelt n) (3+3*((n+5)/3)) :=
  ⟨aroundBelt.witness n,aroundBelt.cost n⟩

theorem aroundBelt.minimum_actual (n : ℕ) :
    leastMark (arcPorts (fromEdge (aroundBelt n)) Finset.univ) (3+3*((n+5)/3)) := by
  obtain ⟨z,_⟩ := aroundBelt.actual n
  have a := (aroundBelt.single n).normalize z
  let g := allNames (necklace n)
  obtain ⟨⟨m,t,y,r⟩,u⟩ := aroundBelt.minimum n
  constructor
  · refine ⟨m ∘ g.symm,(a.tips _).mpr ?_,?_,fun i => r _⟩
    · exact t
    exact (Fintype.sum_equiv g.symm _ _ (fun _ => rfl)).trans y
  intro w s
  exact (u _ ((a.tips _).mp s)).trans_eq
    (Fintype.sum_equiv g _ _ (fun _ => rfl))
end Frontier

end Xinghan.Plane
