import RimProbeWeaveLink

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

lemma card_by_exchange {A : Type} [DecidableEq A] {K L : Finset A}
    (h : (K \ L).card ≤ (L \ K).card) : K.card ≤ L.card := by
  have a := Finset.card_sdiff_add_card_inter K L
  have b := Finset.card_sdiff_add_card_inter L K
  rw [Finset.inter_comm] at b
  omega

/-- The net with all paid gates removed. Passages in this net
    may use the two mark guards, but never a vertical agreement. -/
def baseSheet (R : V → V → Prop) (z t : S → Hue) (x y u v : S)
    (σ : Hue → Hue) (T : Prop) :=
  sheetArc R z t x y u v σ (paySites z t σ) T

def routesWith (R : V → V → Prop) (z t : S → Hue) (x y u v : S)
    (σ : Hue → Hue) (T : Prop) (B : Finset S) (J : S → Prop) :=
  let C := paySites z t σ
  siteCover (baseSheet R z t x y u v σ T) (B ∪ C) (launch C J) (receive C J)

theorem closestSolo.routes (m : Neighbours R) (p : closestSolo R z t x y u v)
    (a : z x ≠ t u) (g : Injective σ) (q : T ∨ CriticalNet R S)
    (b : bids z t σ B J) :
    routesWith R z t x y u v σ T B J := by
  apply siteTest.cover
  intro P r
  have h := p.charge m a g (sheetArc.mask p.fst p.snd g q r)
  exact card_by_exchange ((Finset.card_le_card (b.wins P)).trans
    (h.trans (Finset.card_le_card (splitRead.pays _ B J P))))
end Frontier

end Xinghan.Plane
