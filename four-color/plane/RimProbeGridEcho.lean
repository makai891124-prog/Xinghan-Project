import RimProbeGridChoice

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

/-- Every refill over a two-colour exterior has the complementary
    palette throughout the moving region. -/
theorem closestSolo.inside (p : closestSolo R z t x y x y) (m : fanFrame R S)
    (a : z x ≠ t x) (h : twoOutside z t) (b : soloPaint R l x y)
    (f : respectsFixed z t l) (u : z i ≠ t i) : l i = z x ∨ l i = t x := by
  obtain ⟨d,g⟩ := p.outside m a h
  let e := Equiv.swap (z x) (t x)
  by_contra! v
  have w : e (l i) = l i := Equiv.swap_apply_of_ne_of_ne v.1 v.2
  have k : e (l x) = l x := p.recover m a (d.keep g f) f (b.rename e.injective) b u w
  change Equiv.swap (z x) (t x) (l x) = l x at k
  rcases p.no_third m a b f with q|q
  · rw [q,Equiv.swap_apply_left] at k
    exact a k.symm
  rw [q,Equiv.swap_apply_right] at k
  exact a k
end Frontier

end Xinghan.Plane
