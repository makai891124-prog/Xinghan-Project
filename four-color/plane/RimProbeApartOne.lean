import RimProbeApartRing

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

variable {C : Finset S}

variable {r : Fin 5 → S} {a₀ : Hue}

def loopAtAll (R : V → V → Prop) (i : S) :=
  ∀ z t : S → Hue, edgeLegal (arcPorts R S) z → edgeLegal (arcPorts R S) t →
    z i ≠ t i → comesBack R z t i

theorem forcesHere.iff (m : Neighbours R) : forcesHere R i ↔ loopAtAll R i := by
  refine ⟨fun k _ _ a b => k.loop m a b,?_⟩
  intro k z t a b d
  by_contra p
  obtain ⟨j,_,e⟩ := k z t a b p
  have q : j ≠ i := fun u => m.diff _ _ e.1 (congrArg Subtype.val u)
  exact (arcPorts.proper m).mp a _ _ e.1 ((d _ q).trans e.2)

theorem loopAtAll.iff (m : Neighbours R) : loopAtAll R i ↔ alwaysSees R i :=
  ((alwaysSees.iff m).trans (forcesHere.iff m)).symm

/-- A closed walk at the site can be cut at that site. The remaining
    middle path never uses it, even if the original walk did. -/
def offPoint (L : S → S → Prop) (i u v : S) := u ≠ i ∧ v ≠ i ∧ L u v

lemma away_from_root {L : S → S → Prop} (p : connect L i j) (h : j ≠ i) :
    ∃ w, w ≠ i ∧ L i w ∧ connect (offPoint L i) w j := by
  induction p with
  | refl => exact False.elim (h rfl)
  | @tail u v _ a ih =>
    by_cases g : u = i
    · subst u
      exact ⟨v,h,a,connect_refl _⟩
    obtain ⟨w,b,c,d⟩ := ih g
    exact ⟨w,b,c,connect_trans d (connect_of_rel ⟨g,h,a⟩)⟩

end Frontier

end Xinghan.Plane
