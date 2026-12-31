import RimProbeApartArc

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

variable {T : Prop} {P : S ⊕ S → Prop} {p₀ p₁ : S ⊕ S}

/-- A permutation certificate for the whole set of disagreements
    pointing forward under the same permutation. -/
def forwardReads (z t : S → Hue) (σ : Hue → Hue) : Finset S :=
  (edits z t).filter (fun i => σ (z i) = t i)

lemma forwardReads.mem : i ∈ forwardReads z t σ ↔ z i ≠ t i ∧ σ (z i) = t i := by
  rw [forwardReads,Finset.mem_filter,edits.mem]

theorem freeBound.count (w : freeBound R z t σ) :
    (forwardReads z t σ).card ≤ (paySites z t σ).card := by
  have b : keepsArcs R z (σ ∘ z) (fun _ => True) := fun _ _ _ _ => trivial
  have c : keepsArcs R t (σ ∘ t) (fun _ => False) := fun _ _ h _ => h
  have d : forwardReads z t σ = winSites z t σ (fun _ => True) (fun _ => False) := by
    ext i
    simp [forwardReads.mem,winSites.mem]
  rw [d]
  exact (w _ _ b c).trans (Finset.card_filter_le _ _)

theorem edgeBest.count (p : edgeBest R z t x y u v) (g : Injective σ) :
    (forwardReads z t σ).card ≤ (paySites z t σ).card := by
  have h := p.small _ _ (p.fst.rename g) p.snd
  have k := exchange_by_card h
  have a : forwardReads z t σ = edits z t \ edits (σ ∘ z) t := by
    ext i
    simp only [forwardReads.mem,Finset.mem_sdiff,edits.mem,Function.comp_apply,not_not]
  have b : paySites z t σ = edits (σ ∘ z) t \ edits z t := by
    ext i
    rw [paySites.mem,Finset.mem_sdiff,edits.mem,edits.mem,not_not]
    by_cases d : z i = t i <;> simp [d]
  rwa [a,b]
end Frontier

end Xinghan.Plane
