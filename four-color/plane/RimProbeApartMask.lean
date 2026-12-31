import RimProbeApartMark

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

variable {J : S → Prop} {C : Finset S}

/-- No horizontal ties and no vertical mark guards. Only genuine
    spatial steps in a single copy are available within a passage. -/
inductive plainArc (R : V → V → Prop) (z t : S → Hue) (σ : Hue → Hue) :
    S ⊕ S → S ⊕ S → Prop where
  | first {i j : S} : stepPaint R z σ i j → plainArc R z t σ (.inl i) (.inl j)
  | second {i j : S} : stepPaint R t σ i j → plainArc R z t σ (.inr i) (.inr j)

def freeRoutes (R : V → V → Prop) (z t : S → Hue) (σ : Hue → Hue) :=
  let C := paySites z t σ
  ∀ B J, bids z t σ B J → siteCover (plainArc R z t σ) (B ∪ C) (launch C J) (receive C J)

theorem freeBound.routes (w : freeBound R z t σ) : freeRoutes R z t σ := by
  intro B J d
  apply siteTest.cover
  intro P r
  have k : keepsArcs R z (σ ∘ z) (fun i => P (.inl i)) :=
    fun _ _ a b => r a (.first b)
  have l : keepsArcs R t (σ ∘ t) (fun i => P (.inr i)) :=
    fun _ _ a b => r a (.second b)
  exact card_by_exchange ((Finset.card_le_card (d.wins P)).trans
    ((w _ _ k l).trans (Finset.card_le_card (splitRead.pays _ B J P))))

theorem freeRoutes.bound (h : freeRoutes R z t σ) : freeBound R z t σ := by
  intro U W a b
  have g : obeys (plainArc R z t σ) (Sum.elim U W) := by
    intro i j k r
    cases r with
    | first e => exact a _ _ k e
    | second e => exact b _ _ k e
  have r := siteCover.test (h _ _ (winSites.as_bids z t σ U W)) _ g
  exact (Finset.card_le_card (winSites.routed z t σ U W)).trans
    ((exchange_by_card r).trans (Finset.card_le_card (winSites.debit z t σ U W)))
end Frontier

end Xinghan.Plane
