import RimProbeSquareMix

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {R L : V → V → Prop} {a b c d x i j : V} {U S K W : Finset V}
variable {H J : Prop → Prop → Prop}
variable {u : Fin 4 → V} {f g : V → Hue}

structure SquareBand (L : V → V → Prop) (u : Fin 4 → V) : Prop where
  first : L (u 0) (u 1)
  second : L (u 1) (u 2)
  third : L (u 2) (u 3)
  close : L (u 3) (u 0)

def apartAt (L : V → V → Prop) (a c : V) :=
  ∃ f : V → Hue, Kempe.Proper L f ∧ f a ≠ f c

lemma row_neg (p : apartAt L a c) :
    squareRows L a b c d False False ∨ squareRows L a b c d False True := by
  obtain ⟨f,e,h⟩ := p
  have v : squareRows L a b c d False (f b = f d) := ⟨_,e,iff_false_intro h,Iff.rfl⟩
  exact (two_possibilities (A:=squareRows L a b c d False) v).symm

lemma col_neg (p : apartAt L b d) :
    squareRows L a b c d False False ∨ squareRows L a b c d True False := by
  obtain ⟨f,e,h⟩ := p
  have v : squareRows L a b c d (f a = f c) False := ⟨_,e,Iff.rfl,iff_false_intro h⟩
  exact (two_possibilities (A:=fun t => squareRows L a b c d t False) v).symm

variable [Fintype V]

theorem square_ways (s : diskOrderOn (allEdges L) u) (h : SquareBand L u)
    (v : apartAt L (u 0) (u 2)) (t : apartAt L (u 1) (u 3)) :
    BothWays (squareRows L (u 0) (u 1) (u 2) (u 3)) := by
  refine ⟨row_neg v,col_neg t,?_⟩
  obtain ⟨f,p,k⟩ := v
  by_cases a : f (u 1) = f (u 3)
  · exact .inr ⟨_,p,iff_false_intro k,iff_true_intro a⟩
  obtain ⟨g,q,r⟩ := align_square p h.first h.second h.third h.close k a
  exact mix_square s q r

end Frontier

end Xinghan.Plane
