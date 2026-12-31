import RimProbeWeavePaid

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

/-- Directed graph on two copies of the vertices. Horizontal arcs
    implement one permutation. Vertical arcs synchronize old equalities
    except at F. The two directed mark guards enforce distinct marks.
    T enables ties along the marked edges for arbitrary graphs. -/
inductive sheetArc (R : V → V → Prop) (z t : S → Hue) (x y u v : S)
    (σ : Hue → Hue) (F : Finset S) (T : Prop) : S ⊕ S → S ⊕ S → Prop where
  | first {i j : S} : stepPaint R z σ i j → sheetArc R z t x y u v σ F T (.inl i) (.inl j)
  | second {i j : S} : stepPaint R t σ i j → sheetArc R z t x y u v σ F T (.inr i) (.inr j)
  | tie₁ : T → sheetArc R z t x y u v σ F T (.inl x) (.inl y)
  | tie₂ : T → sheetArc R z t x y u v σ F T (.inl y) (.inl x)
  | tie₃ : T → sheetArc R z t x y u v σ F T (.inr u) (.inr v)
  | tie₄ : T → sheetArc R z t x y u v σ F T (.inr v) (.inr u)
  | mark₁ : σ (z x) = t u → sheetArc R z t x y u v σ F T (.inl x) (.inr u)
  | mark₂ : σ (t u) = z x → sheetArc R z t x y u v σ F T (.inr u) (.inl x)
  | across {i : S} : i ∈ paySites z t σ → i ∉ F →
      sheetArc R z t x y u v σ F T (.inl i) (.inr i)
  | back {i : S} : i ∈ paySites z t σ → i ∉ F →
      sheetArc R z t x y u v σ F T (.inr i) (.inl i)

def obeys {A : Type} (L : A → A → Prop) (P : A → Prop) : Prop :=
  ∀ ⦃i j⦄, P i → L i j → P j

lemma obeys.walk {A : Type} {L : A → A → Prop} {Q : A → Prop} {i j : A}
    (h : obeys L Q) (d : Q i) (r : connect L i j) : Q j := by
  induction r with
  | refl => exact d
  | tail _ e hi => exact h hi e

lemma obeys.reach {A : Type} (L : A → A → Prop) (i : A) : obeys L (connect L i) :=
  fun _ _ d e => connect_trans d (connect_of_rel e)
end Frontier

end Xinghan.Plane
