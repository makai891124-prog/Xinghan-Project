import RimProbeBoxInner

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {I J : Type} {s : I → I} {i : I} {j : Fin 5}

lemma tile_three (P : Fin 3 → Prop) (h : P 0 ∧ P 1 ∧ P 2) : ∀ j, P j := by
  intro j
  have k := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j
  obtain ⟨a,b,c⟩ := h
  rcases k with rfl|rfl|rfl <;> assumption

lemma walkRim.sides (s : I → I) (i : I) :
    ∀ j, arcStart (wallEnds s) (walkRim s i j) = Sum.inl (beltGate s i j) ∧
       arcStart (wallEnds s) (flipArc (walkRim s i j)) = Sum.inl (beltGate s i (j+1)) := by
  apply five_all
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

theorem floorCode.steps (s : I → I) : follows (floorCode s) (wallEnds s) := by
  unfold follows
  rintro ⟨⟨i,_|j,t⟩,l⟩
  · revert t l
    apply tile_three
    exact ⟨tile_three _ ⟨rfl,rfl,rfl⟩,tile_three _ ⟨rfl,rfl,rfl⟩,tile_three _ ⟨rfl,rfl,rfl⟩⟩
  revert l t
  apply tile_three
  refine ⟨?_,?_,?_⟩
  · apply tile_three
    exact ⟨(walkRim.sides s i j).2.symm,rfl,rfl⟩
  · apply tile_three
    exact ⟨rfl,rfl,rfl⟩
  apply tile_three
  exact ⟨(walkRim.sides s i j).1,rfl,rfl⟩
