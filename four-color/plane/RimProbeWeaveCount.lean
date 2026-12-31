import RimProbeWeavePatch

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

variable {I : Finset Hue} {f g : S → Hue}

/-- Put the two restricted graphs on the original vertices, keeping
    an edge if either panel needs its ends to be different. -/
def overlayEdge (R : V → V → Prop) (z t : S → Hue) (I : Finset Hue) (i j : S) :=
  R i j ∧ ((z i ∈ I ∧ z j ∈ I ∧ z i ≠ z j) ∨
    (t i ∈ I ∧ t j ∈ I ∧ t i ≠ t j))

def overlayColour (R : V → V → Prop) (z t : S → Hue) (I : Finset Hue) :=
  ∃ f : S → Hue, (∀ i, f i ∈ I) ∧ ∀ i j, overlayEdge R z t I i j → f i ≠ f j

theorem overlayColour.iff (q : I.Nonempty) :
    overlayColour R z t I ↔ enoughSplits R z t I ∅ := by
  rw [enoughSplits.none_iff]
  constructor
  · rintro ⟨f,k,p⟩
    exact ⟨f,⟨fun i _ => k i,fun i j a b c d => p i j ⟨a,.inl ⟨b,c,d⟩⟩⟩,
      fun i _ => k i,fun i j a b c d => p i j ⟨a,.inr ⟨b,c,d⟩⟩⟩
  rintro ⟨f,k,l⟩
  obtain ⟨r,h⟩ := q
  let g := fun i => if f i ∈ I then f i else r
  have a : ∀ i, g i ∈ I := by
    intro i
    unfold g
    split <;> assumption
  refine ⟨g,a,?_⟩
  rintro i j ⟨e,⟨b,c,d⟩|⟨b,c,d⟩⟩
  · simp only [g,ite_eq_left (k.inside i b),ite_eq_left (k.inside j c)]
    exact k.proper _ _ e b c d
  simp only [g,ite_eq_left (l.inside i b),ite_eq_left (l.inside j c)]
  exact l.proper _ _ e b c d
end Frontier

end Xinghan.Plane
