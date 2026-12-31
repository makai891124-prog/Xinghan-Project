import RimProbeGridFour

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

variable {P : S → Prop}

theorem fillsTriangles.all (m : fanFrame R S) (g : fillsTriangles R P)
    (h : R i j) (a : P i) (b : P j) (k : S) : P k := by
  let Q := fun i : S => P i ∧ ∃ j : S, R i j ∧ P j
  let K := S.filter (fun v => ∃ u : v ∈ S, Q ⟨v,u⟩)
  have mem (v : S) : v.val ∈ K ↔ Q v := by
    constructor
    · intro t
      obtain ⟨_,_,u⟩ := Finset.mem_filter.mp t
      exact u
    exact fun t => Finset.mem_filter.mpr ⟨v.property,v.property,t⟩
  have left : K.Nonempty := ⟨i.val,(mem i).mpr ⟨a,j,h,b⟩⟩
  have sub : K ⊆ S := Finset.filter_subset _ _
  have no : fence R K ∅ := by
    intro u t v w r
    let d : S := ⟨u,sub t⟩
    let e : S := ⟨v,(m.names _ _ r).2⟩
    obtain ⟨l,y,s,f⟩ := (mem d).mp t
    exact False.elim (w ((mem e).mpr ⟨g.star m l f s r,d,m.simple.back _ _ r,l⟩))
  by_contra t
  have c : k.val ∉ K := fun f => t ((mem k).mp f).1
  apply m.connected
  exact ⟨K,by simpa using sub,left,⟨k.val,by simpa using And.intro k.property c⟩,no⟩

end Frontier

end Xinghan.Plane
