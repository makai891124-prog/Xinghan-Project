import RimProbeBoxSteps

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {I J : Type} {s : I → I} {i : I} {j : Fin 5}

theorem wallEnds.hits [Nonempty I] (s : I → I) :
    Surjective (arcStart (wallEnds s)) := by
  obtain ⟨a⟩ := ‹Nonempty I›
  rintro ((b|⟨i,j⟩)|⟨i,_|j⟩)
  · cases b
    · exact ⟨endBase a 0 false,rfl⟩
    exact ⟨endBase a 5 true,rfl⟩
  · revert j
    apply tile_three
    exact ⟨⟨endBase i 1 false,rfl⟩,⟨endBase i 2 false,rfl⟩,⟨endBase i 3 false,rfl⟩⟩
  · exact ⟨endArm i 0 2 true,rfl⟩
  exact ⟨endArm i j 0 false,rfl⟩

def tileRead (s : I → I) (c : StripWall I → J) : Prop :=
  ∀ d, c (floorCode s d).1 = c (floorCode s (roll3 d)).1

variable {c : StripWall I → J}

lemma tileRead.rim (h : tileRead s c) (i : I) (j : Fin 5) :
    c (walkRim s i j).1 = c (walkRim s i (j+1)).1 := by
  have a : c (walkRim s i j).1 = c (i,.inr (j,1)) := h ((i,some j,0),0)
  have b : c (i,.inr (j,1)) = c (i,.inr (j+1,0)) := h ((i,some j,1),0)
  have d : c (i,.inr (j+1,0)) = c (walkRim s i (j+1)).1 := h ((i,some (j+1),0),2)
  exact a.trans (b.trans d)

lemma tileRead.base (h : tileRead s c) (i : I) (j : Fin 5) :
    c (i,.inl 0) = c (walkRim s i j).1 := by
  revert j
  apply five_all
  have a := h.rim i 0
  have b := a.trans (h.rim i 1)
  have d := b.trans (h.rim i 2)
  exact ⟨rfl,a,b,d,d.trans (h.rim i 3)⟩
end Frontier

end Xinghan.Plane
