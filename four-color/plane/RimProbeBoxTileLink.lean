import RimProbeBoxTileRead

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {I J : Type} {s : I → I} {i : I} {j : Fin 5}

variable {c : StripWall I → J}

lemma tileRead.outer (h : tileRead s c) (i : I) :
    ∀ k, c (i,.inl 0) = c (i,.inl k) := by
  have u : c (i,.inl 3) = c (i,.inl 4) := h ((i,none,0),0)
  have v : c (i,.inl 2) = c (i,.inl 5) := h ((i,none,1),0)
  have w : c (i,.inl 5) = c (i,.inl 6) := h ((i,none,1),1)
  apply belt_slots
  exact ⟨rfl,h.base i 1,h.base i 2,h.base i 3,(h.base i 3).trans u,
    (h.base i 2).trans v,(h.base i 2).trans (v.trans w)⟩

lemma tileRead.inner (h : tileRead s c) (i : I) (j : Fin 5) :
    ∀ k, c (i,.inl 0) = c (i,.inr (j,k)) := by
  have u : c (i,.inr (j,0)) = c (walkRim s i j).1 := h ((i,some j,0),2)
  have v : c (walkRim s i j).1 = c (i,.inr (j,1)) := h ((i,some j,0),0)
  have w : c (i,.inr (j,3)) = c (i,.inr (j,1)) := h ((i,some j,1),2)
  have a : c (i,.inr (j,2)) = c (i,.inr (j,3)) := h ((i,some j,2),2)
  have b := (h.base i j).trans v
  apply four_slots
  exact ⟨(h.base i j).trans u.symm,b,b.trans (w.symm.trans a.symm),b.trans w.symm⟩

lemma tileRead.cell (h : tileRead s c) (z : StripWall I) : c (z.1,.inl 0) = c z := by
  rcases z with ⟨i,a|⟨j,k⟩⟩
  · exact h.outer i a
  exact h.inner i j k
end Frontier

end Xinghan.Plane
