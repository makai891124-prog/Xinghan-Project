import RimProbeApartMask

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

/-- The full two-layer walk graph, with all synchronization
    edges except at a specified set F. -/
inductive freeArc (R : V → V → Prop) (z t : S → Hue) (σ : Hue → Hue) (F : Finset S) :
    S ⊕ S → S ⊕ S → Prop where
  | level {p q : S ⊕ S} : plainArc R z t σ p q → freeArc R z t σ F p q
  | across {i : S} : i ∈ paySites z t σ → i ∉ F → freeArc R z t σ F (.inl i) (.inr i)
  | back {i : S} : i ∈ paySites z t σ → i ∉ F → freeArc R z t σ F (.inr i) (.inl i)

lemma freeBound.cut (w : freeBound R z t σ) (r : obeys (freeArc R z t σ F) P) :
    (winSites z t σ (fun i => P (.inl i)) (fun i => P (.inr i))).card ≤ F.card := by
  have k : keepsArcs R z (σ ∘ z) (fun i => P (.inl i)) :=
    fun _ _ a b => r a (.level (.first b))
  have l : keepsArcs R t (σ ∘ t) (fun i => P (.inr i)) :=
    fun _ _ a b => r a (.level (.second b))
  refine (w _ _ k l).trans (Finset.card_le_card ?_)
  intro i e
  obtain ⟨h,c⟩ := Finset.mem_filter.mp e
  exact by_contra fun n => c ⟨fun a => r a (.across h n),fun a => r a (.back h n)⟩

theorem freeBound.cross (w : freeBound R z t σ)
    (d : z i ≠ t i) (h : σ (z i) = t i) :
    connect (freeArc R z t σ ∅) (.inl i) (.inr i) := by
  let P := connect (freeArc R z t σ ∅) (.inl i)
  by_contra a
  have r := w.cut (obeys.reach (freeArc R z t σ ∅) (.inl i))
  have b : (winSites z t σ (fun i => P (.inl i)) (fun i => P (.inr i))).Nonempty :=
    ⟨i,winSites.mem.mpr ⟨d,.inl ⟨connect_refl _,a,h⟩⟩⟩
  rw [Finset.card_empty] at r
  exact (not_le.mpr (Finset.card_pos.mpr b)) r
end Frontier

end Xinghan.Plane
