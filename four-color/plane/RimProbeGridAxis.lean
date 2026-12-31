import RimProbeGridFix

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

theorem isolatedPair.seen (m : Neighbours R) (a : isolatedPair R z x y)
    (h : seesTwo R x y i) : z i = z x ∨ z i = z y := by
  obtain ⟨j,k,f,g,p,q,r⟩ := h
  have t := (arcPorts.proper m).mp a.legal
  obtain ⟨b,c⟩ := a.ring m f
  obtain ⟨d,e⟩ := a.ring m g
  rcases hue_in_four (t _ _ a.link) b d c e (t _ _ p) (z i) with l|l|l|l
  · exact .inl l
  · exact .inr l
  · exact False.elim (t _ _ q l)
  exact False.elim (t _ _ r l)

def nearTriangle (R : V → V → Prop) (x y : S) : Prop :=
  ∃ i j k, seesTwo R x y i ∧ seesTwo R x y j ∧ seesTwo R x y k ∧
    R i j ∧ R j k ∧ R i k

theorem nearTriangle.no_isolated (m : Neighbours R) (p : nearTriangle R x y) :
    ¬∃ l, isolatedPair R l x y := by
  rintro ⟨l,a⟩
  obtain ⟨i,j,k,f,g,h,r,s,t⟩ := p
  have q := (arcPorts.proper m).mp a.legal
  have u := q _ _ r
  have v := q _ _ s
  have d := q _ _ t
  have i₀ := a.seen m f
  have j₀ := a.seen m g
  have k₀ := a.seen m h
  grind

theorem nearTriangle.always (m : Neighbours R) (p : nearTriangle R x y)
    (q : soloPaint R z x y) (k : soloPaint R t x y) : ∃ σ, gridMatch z t x σ :=
  gridMatch.of_no_isolated m q k (p.no_isolated m)

end Frontier

end Xinghan.Plane
