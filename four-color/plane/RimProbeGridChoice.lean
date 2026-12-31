import RimProbeGridBoth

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

/-- If the agreements use at most two colours, neither mark is among them. -/
theorem closestSolo.outside (p : closestSolo R z t x y x y) (m : fanFrame R S)
    (a : z x ≠ t x) (h : twoOutside z t) :
    unshared z t (z x) ∧ unshared z t (t x) := by
  obtain ⟨i,u,j,k,e,f,g,b,c⟩ := p.first_spot m a
  have l := p.fst.fixed_ne a p.snd.equal.symm b e
  have q := h.rigid b c l (p.fst.fixed_ne a p.snd.equal.symm b g)
    (p.fst.fixed_ne a p.snd.equal.symm c f)
  have j₁ := p.snd.fixed_ne a.symm p.fst.equal.symm b.symm g
  have k₁ := p.snd.fixed_ne a.symm p.fst.equal.symm c.symm f
  rw [←b] at j₁
  rw [←c] at k₁
  have r := h.rigid b c l j₁ k₁
  have w := p.force_swap a u r q
  constructor
  · apply r.acted q
    rw [←w,Equiv.swap_apply_self]
    exact fun e => a (w.symm.trans e.symm)
  apply r.acted q
  rw [w]
  exact a
end Frontier

end Xinghan.Plane
