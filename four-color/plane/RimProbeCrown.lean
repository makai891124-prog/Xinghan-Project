import RimProbeStripes

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {f : V → Hue}
variable {u : Fin 10 → V} {P : Fin 10 → Fin 10 → Prop}


variable {t : Deca}

variable {R : V → V → Prop}
variable [Fintype V]

theorem anchor_return (q : diskOrderOn (allEdges R) u) {a : Hue}
    (p : Kempe.Proper R f) (b : anchors (f ∘ u) a) (e : separatedOdds (f ∘ u) a) :
    ∃ g, connect (inkStep R) f g ∧ Kempe.Proper R g ∧ FillTen (g ∘ u) := by
  by_contra no
  apply anchored_exit b e
  refine ⟨V,allEdges R,u,sector R f,⟨q,sector_free R f,?_,?_⟩,f,sector_mem.mpr (connect_refl _),rfl⟩
  · exact fun σ g m => sector_stable R f _ m _ (.inr ⟨σ,rfl⟩)
  · intro g m h
    exact no ⟨g,sector_mem.mp m,turns_keep p (sector_mem.mp m),h⟩

theorem anchored_rim (z : RimArc R u) {a : Hue} (p : Kempe.Proper R f)
    (b : anchors (f ∘ u) a) :
    ∃ g, connect (inkStep R) f g ∧ Kempe.Proper R g ∧ FillTen (g ∘ u) := by
  have m {i j : Fin 10} (q : i.val + 1 = j.val) (e : f (u i) = a) : f (u j) ≠ a := by
    rw [← e]
    exact (proper_diff p (z.edge ⟨by omega,by intro k h; omega⟩)).symm
  apply anchor_return (rim_disk z) p b
  exact ⟨m (j:=1) (i:=0) rfl b.1,m (j:=3) (i:=2) rfl b.2.1,
    m (j:=5) (i:=4) rfl b.2.2.1,m (j:=7) (i:=6) rfl b.2.2.2.1,
    m (j:=9) (i:=8) rfl b.2.2.2.2⟩

end Frontier

end Xinghan.Plane
