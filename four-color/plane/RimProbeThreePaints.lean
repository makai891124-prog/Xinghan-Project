import RimProbeSevenAround

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {x y : V} {S : Finset V}
variable {p q : Fin 6 → V} {f : V → Hue}

variable {a b c : Hue} {l : V → Hue}

def paintsTriangle (l f : V → Hue) (x : V) (p : Fin 6 → V) (a b c : Hue) :=
  l (p 4) = a ∧ l (p 5) = b ∧ l x = c ∧ ∀ v, v ∉ coreThree x p → l v = f v

lemma PairOnSix.patch (h : PairOnSix R S x p q) (f : V → Hue) (a b c : Hue) :
    ∃ l, paintsTriangle l f x p a b c := by
  let l (i : V) := if i = x then c else if i = p 4 then a else if i = p 5 then b else f i
  have r (i) := (h.graph.simple.diff _ _ (h.fan.spoke i)).symm
  refine ⟨l,?_,?_,ite_eq_left rfl,?_⟩
  · simp only [l,ite_eq_right (r 4),ite_true]
  · simp only [l,ite_eq_right (r 5),ite_eq_right (h.fan.inj.ne (by decide : (5:Fin 6) ≠ 4)),
      ite_true]
  intro i t
  obtain ⟨d,e⟩ := not_or.mp (mt in_three.mpr t)
  obtain ⟨v,w⟩ := not_or.mp e
  simp [l,d,v,w]

variable [Fintype V]

lemma PairOnSix.internal (h : PairOnSix R S x p q)
    (m : triangleRoom (f ∘ sevenAround p q) a b c) (k : paintsTriangle l f x p a b c)
    {v w} (r : v ∈ coreThree x p) (e : R v w) : l v ≠ l w := by
  obtain ⟨ab,bc,ca,g0,g1,g2,h2,h3,h4,k4,k5,k6,k0⟩ := m
  obtain ⟨i,j,y,z⟩ := k
  have d (s) : l (sevenAround p q s) = (f ∘ sevenAround p q) s := z _ (h.far s)
  rcases in_three.mp r with rfl|rfl|rfl
  · rw [y]
    obtain ⟨s,rfl⟩ := h.fan.full _ e
    match s with
    | 0 => exact fun t => k4 (t.trans (d 4))
    | 1 => exact fun t => k5 (t.trans (d 5))
    | 2 => exact fun t => k6 (t.trans (d 6))
    | 3 => exact fun t => k0 (t.trans (d 0))
    | 4 => exact fun t => ca (t.trans i)
    | 5 => exact fun t => bc.symm (t.trans j)
  · rw [i]
    rcases outer_five h.fan (by decide) h.graph h.off h.left e with rfl|rfl|rfl|rfl|rfl
    · exact fun t => g1 (t.trans (d 1))
    · exact fun t => g2 (t.trans (d 2))
    · exact fun t => ca.symm (t.trans y)
    · exact fun t => g0 (t.trans (d 0))
    exact fun t => ab (t.trans j)
  rw [j]
  rcases outer_five h.fan (by decide) h.graph h.off h.right e with rfl|rfl|rfl|rfl|rfl
  · exact fun t => h2 (t.trans (d 2))
  · exact fun t => h3 (t.trans (d 3))
  · exact fun t => bc (t.trans y)
  · exact fun t => ab.symm (t.trans i)
  exact fun t => h4 (t.trans (d 4))

end Frontier

end Xinghan.Plane
