import RimProbeGridTwo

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

/-- Any one colour can be avoided at some agreement of a closest
    pair. This uses only the shared marked edge and the two optimality tests. -/
theorem closestSolo.other_fixed (p : closestSolo R z t x y x y)
    (a : z x ≠ t x) (g : gridMatch z t x σ) (r : Hue) :
    ∃ i, z i = t i ∧ t i ≠ r := by
  obtain ⟨i,k,_,d,h⟩ := g.avoid r
  by_cases u : z i = t i
  · exact ⟨_,u,h⟩
  obtain ⟨τ,f,m,w,b⟩ := adjust_away k a d h
  obtain ⟨j,q,n⟩ := p.some_moved a f b u w
  exact ⟨j,q,fun e => n (by rw [e,m])⟩

theorem closestSolo.two_colours (m : CriticalNet R S)
    (p : closestSolo R z t x y x y) (a : z x ≠ t x) :
    ∃ i j, z i = t i ∧ z j = t j ∧ z i ≠ z j := by
  obtain ⟨σ,g⟩ := gridMatch.exists_match m p.fst p.snd
  obtain ⟨i,c,_⟩ := p.other_fixed a g (t x)
  obtain ⟨j,d,u⟩ := p.other_fixed a g (t i)
  exact ⟨i,j,c,d,by rw [c,d]; exact u.symm⟩

end Frontier

end Xinghan.Plane
