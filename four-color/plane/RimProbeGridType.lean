import RimProbeGridFill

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

theorem closestSolo.exchange (p : closestSolo R z t x y x y) (m : fanFrame R S)
    (a : z x ≠ t x) (h : twoOutside z t) :
    t = Equiv.swap (z x) (t x) ∘ z := by
  obtain ⟨d,g⟩ := p.outside m a h
  have k := p.binary_fill m a h (p.fst.rename (Equiv.swap (z x) (t x)).injective)
    (d.keep g (fun _ _ => rfl))
  apply Eq.symm
  apply k.resolve_left
  intro u
  have w := congrFun u x
  rw [Function.comp_apply,Equiv.swap_apply_left] at w
  exact a w.symm

lemma twoOutside.of_misses (a : r ≠ s) (d : unshared z t r) (g : unshared z t s) :
    twoOutside z t := by
  obtain ⟨c,h,k⟩ := hue_outside_three r s s
  obtain ⟨b,u,v,e⟩ := hue_outside_three r s c
  refine ⟨c,b,?_⟩
  intro i q
  have j := hue_in_four a h.symm u.symm k.1.symm v.symm e.symm (z i)
  exact (j.resolve_left (d i q)).resolve_left (g i q)

theorem closestSolo.exterior_iff (p : closestSolo R z t x y x y) (m : fanFrame R S)
    (a : z x ≠ t x) :
    twoOutside z t ↔ t = Equiv.swap (z x) (t x) ∘ z := by
  refine ⟨p.exchange m a,fun h => twoOutside.of_misses a ?_ ?_⟩
  · intro i k u
    rw [h,Function.comp_apply,u,Equiv.swap_apply_left] at k
    exact a k
  intro i k u
  rw [h,Function.comp_apply,u,Equiv.swap_apply_right] at k
  exact a k.symm
end Frontier

end Xinghan.Plane
