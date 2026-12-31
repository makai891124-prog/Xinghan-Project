import RimProbeCutContract

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

def cutRepair (E : Finset (V × V)) (x : V → Bool) (e : V × V) :=
  ∃ y, uncovered E x y = {e}

def interiorCut (E : Finset (V × V)) (x y : V → Bool) :=
  E.filter fun a => x a.1 = x a.2 ∧ y a.1 ≠ y a.2

lemma interiorCut.mem {a : V × V} :
    a ∈ interiorCut E x y ↔ a ∈ E ∧ x a.1 = x a.2 ∧ y a.1 ≠ y a.2 := by
  simp [interiorCut]

lemma cutRepair.sits {e : V × V} (r : cutRepair E x e) :
    e ∈ E ∧ x e.1 = x e.2 := by
  obtain ⟨y,a⟩ := r
  have g := uncovered.mem.mp (show e ∈ uncovered E x y from a ▸ Finset.mem_singleton_self e)
  exact ⟨g.1,g.2.1⟩

theorem MaximalNet.cut_repair [Fintype V] (z : MaximalNet R S)
    {e : S × S} (d : e ∈ arcPorts R S) :
    ∃ x ∈ shadeSet (arcPorts R S) (S.card-2), cutRepair (arcPorts R S) x e := by
  obtain ⟨a,c⟩ := arcPorts.full_bound z.simple z.drawn z.names z.port_size
  obtain ⟨i,j,l⟩ := CriticalNet.one_bad z.toCriticalNet d
  obtain ⟨x,y,w,r⟩ := a.one_left c l
  exact ⟨x,shadeSet.mem.mpr w,y,r⟩
end Frontier

end Xinghan.Plane
