import RimProbeGridOpen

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
variable {I J H : Finset Hue} {r s : Hue}
variable {F : Finset S} {j₀ : S × S}

variable {d₁ d₂ : S → Hue}

lemma respectsFixed.subset (f : respectsFixed z t d₁) (g : respectsFixed z t d₂) :
    edits d₁ d₂ ⊆ edits z t := by
  intro i a
  rw [edits.mem] at a ⊢
  exact fun q => a ((f i q).symm.trans (g i q))

theorem closestSolo.reselect (p : closestSolo R z t x y x y)
    (f : respectsFixed z t d₁) (g : respectsFixed z t d₂)
    (b : soloPaint R d₁ x y) (c : soloPaint R d₂ x y)
    (h : d₁ x = z x) (k : d₂ x = t x) :
    edits d₁ d₂ = edits z t ∧ closestSolo R d₁ d₂ x y x y := by
  have r := Finset.eq_of_subset_of_card_le (f.subset g) (p.small _ _ b c h k)
  refine ⟨r,b,c,?_⟩
  intro r₁ r₂ q v a u
  rw [r]
  exact p.small _ _ q v (a.trans h) (u.trans k)

theorem closestSolo.recover (p : closestSolo R z t x y x y) (m : fanFrame R S)
    (a : z x ≠ t x) (f : respectsFixed z t d₁) (g : respectsFixed z t d₂)
    (b : soloPaint R d₁ x y) (c : soloPaint R d₂ x y)
    (v : z i ≠ t i) (w : d₁ i = d₂ i) : d₁ x = d₂ x := by
  have h := p.no_third m a b f
  have k := p.no_third m a c g
  have n := edits.mem.mpr v
  rcases h with h|h <;> rcases k with k|k
  · exact h.trans k.symm
  · rw [←(p.reselect f g b c h k).1] at n
    exact False.elim (edits.mem.mp n w)
  · rw [←(p.reselect g f c b k h).1] at n
    exact False.elim (edits.mem.mp n w.symm)
  exact h.trans k.symm

end Frontier

end Xinghan.Plane
