import RimProbeGridKey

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

theorem borderSpot.read (m : fanFrame R S) (p : closestSolo R z t x y x y)
    (a : z x ≠ t x) (k : borderSpot R z t i)
    (b : soloPaint R l x y) (f : respectsFixed z t l) :
    (l i = z i ↔ l x = z x) ∧ (l i = t i ↔ l x = t x) := by
  have u : l i = z i → l x = z x := p.recover m a f (fun _ _ => rfl) b p.fst k.1
  have v : l i = t i → l x = t x := p.recover m a f (fun _ h => h) b p.snd k.1
  have h := k.two p a b f
  refine ⟨⟨u,fun r => ?_⟩,v,fun r => ?_⟩
  · exact h.resolve_right (fun s => a (r.symm.trans (v s)))
  exact h.resolve_left (fun s => a ((u s).symm.trans r))

theorem borderSpot.both_ways (m : fanFrame R S) (p : closestSolo R z t x y x y)
    (a : z x ≠ t x) (k : borderSpot R z t i)
    {d₁ d₂ : S → Hue} (b : soloPaint R d₁ x y) (c : soloPaint R d₂ x y)
    (f : respectsFixed z t d₁) (g : respectsFixed z t d₂) :
    d₁ i = d₂ i ↔ d₁ x = d₂ x := by
  refine ⟨p.recover m a f g b c k.1,fun r => ?_⟩
  obtain ⟨h,u⟩ := k.read m p a b f
  obtain ⟨e,v⟩ := k.read m p a c g
  rcases p.no_third m a b f with q|q
  · exact (h.mpr q).trans (e.mpr (r.symm.trans q)).symm
  exact (u.mpr q).trans (v.mpr (r.symm.trans q)).symm

end Frontier

end Xinghan.Plane
