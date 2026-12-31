import RimProbePipeFlood

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

/-- No choice among orientations or lists of graphs is needed. -/
def bestDemand (G : Hypermap D) (b : Site G → ℤ) (f : D → ℤ) : Prop :=
  UnitStream G f ∧ ∀ g, UnitStream G g → missedDemand G b f ≤ missedDemand G b g

theorem bestDemand.exists_best (G : Hypermap D) (b : Site G → ℤ) :
    ∃ f, bestDemand G b f := by
  have s : UnitStream G (fun _ => 0) := ⟨fun _ => by simp,fun _ => by simp⟩
  let q : ℕ → Prop := fun n => ∃ f, UnitStream G f ∧ (missedDemand G b f).toNat = n
  have v : ∃ n, q n := ⟨_,_,s,rfl⟩
  obtain ⟨f,p,m⟩ := Nat.find_spec v
  refine ⟨f,p,?_⟩
  intro g k
  have y := Nat.find_min' v (show q (missedDemand G b g).toNat from ⟨_,k,rfl⟩)
  have d := missedDemand.nonneg G b g
  omega

lemma unitAt.sum (G : Hypermap D) (i : Site G) :
    (∑ j, unitAt i j) = 1 := by simp [unitAt]

end Frontier

end Xinghan.Plane
