import RimProbeGridMany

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

/-- The fixed exterior permits exactly the original two marked colours. -/
theorem closestSolo.no_third (m : fanFrame R S)
    (p : closestSolo R z t x y x y) (a : z x ≠ t x)
    (c : soloPaint R l x y) (q : respectsFixed z t l) :
    l x = z x ∨ l x = t x := by
  by_contra! r
  have h := p.third a c q (Ne.symm r.1) (Ne.symm r.2)
  obtain ⟨i,j,k,u,v⟩ := p.fixed_edge m a
  exact a (h.all m k u v x)

theorem closestSolo.exact_marks (m : fanFrame R S)
    (p : closestSolo R z t x y x y) (a : z x ≠ t x) (r : Hue) :
    (∃ l, soloPaint R l x y ∧ respectsFixed z t l ∧ l x = r) ↔ r = z x ∨ r = t x := by
  constructor
  · rintro ⟨l,c,q,rfl⟩
    exact p.no_third m a c q
  rintro (rfl|rfl)
  · exact ⟨z,p.fst,fun _ _ => rfl,rfl⟩
  exact ⟨t,p.snd,fun _ h => h,rfl⟩

end Frontier

end Xinghan.Plane
