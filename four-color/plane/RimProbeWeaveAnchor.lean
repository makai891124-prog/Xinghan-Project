import RimProbeWeaveJoin

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}

variable {d₁ d₂ : S → Hue} {W : S → Prop} {F H B : Finset S}

def splitRead (U W : S → Prop) (i : S) := ¬ (U i ↔ W i)

/-- A movable vertical agreement is the only kind of site at which
    two independent changes can destroy a previously equal read. -/
def paySites (z t : S → Hue) (σ : Hue → Hue) : Finset S :=
  (fixedNodes z t).filter fun i => σ (z i) ≠ z i

lemma paySites.mem : i ∈ paySites z t σ ↔ z i = t i ∧ σ (z i) ≠ z i := by
  rw [paySites,Finset.mem_filter,fixedNodes.mem]

lemma paySites.swap (z t : S → Hue) (σ : Hue → Hue) :
    paySites z t σ = paySites t z σ := by
  ext i
  rw [mem,mem]
  exact ⟨fun ⟨a,b⟩ => ⟨a.symm,by rwa [←a]⟩,fun ⟨a,b⟩ => ⟨a.symm,by rwa [←a]⟩⟩

def winSites (z t : S → Hue) (σ : Hue → Hue) (U W : S → Prop) : Finset S :=
  (edits z t).filter fun i =>
    (U i ∧ ¬ W i ∧ σ (z i) = t i) ∨ (W i ∧ ¬ U i ∧ σ (t i) = z i)

lemma winSites.mem : i ∈ winSites z t σ U W ↔ z i ≠ t i ∧
    ((U i ∧ ¬ W i ∧ σ (z i) = t i) ∨ (W i ∧ ¬ U i ∧ σ (t i) = z i)) := by
  rw [winSites,Finset.mem_filter,edits.mem]
end Frontier

end Xinghan.Plane
