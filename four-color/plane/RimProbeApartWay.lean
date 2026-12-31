import RimProbeApartSpot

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

def rimReach (R : V → V → Prop) (z t : S → Hue) (r : Fin 5 → S) (a : Hue) (j : S) :=
  ∃ i, z (r i) = a ∧ connect (forceArc R z t) (r i) j

lemma rimReach.keeps (R : V → V → Prop) (z t : S → Hue) (r : Fin 5 → S) (a : Hue) :
    keepsArcs R z t (rimReach R z t r a) := by
  rintro i j ⟨k,d,h⟩ g
  exact ⟨k,d,connect_trans h (connect_of_rel g)⟩

theorem rimRoute.iff (m : Neighbours R)
    (b : edgeLegal (arcPorts R S) z) (c : edgeLegal (arcPorts R S) t) :
    ¬rimRoute R z t r a₀ ↔ ∃ l, twinChoice z t l ∧ edgeLegal (arcPorts R S) l ∧
      rimAvoids (l ∘ r) a₀ := by
  constructor
  · intro h
    refine ⟨_,copyOn.choice z t _,copyOn.valid m b c (rimReach.keeps R z t r a₀),?_⟩
    intro i e
    change copyOn z t _ (r i) = a₀ at e
    by_cases v : rimReach R z t r a₀ (r i)
    · rw [copyOn.in_set v] at e
      obtain ⟨k,a,d⟩ := v
      exact h ⟨k,i,a,e,d⟩
    rw [copyOn.out_set v] at e
    exact v ⟨i,e,connect_refl _⟩
  rintro ⟨l,k,d,h⟩ ⟨i,j,p,q,e⟩
  have g : l (r i) = t (r i) :=
    (k (r i)).resolve_left (fun a => h i (a.trans p))
  exact h j (((k.closed m d).path g e).trans q)

end Frontier

end Xinghan.Plane
