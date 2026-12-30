import RimProbeBoxOuter

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {I J : Type} {s : I → I} {i : I} {j : Fin 5}

lemma four_slots (P : Fin 4 → Prop) (h : P 0 ∧ P 1 ∧ P 2 ∧ P 3) : ∀ i, P i := by
  intro i
  have t : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
    (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i
  obtain ⟨a,b,c,d⟩ := h
  rcases t with rfl|rfl|rfl|rfl <;> assumption

lemma floorCode.inside (s : I → I) (i : I) (j : Fin 5) :
    ∀ k b, appears s (endArm i j k b) := by
  have u : j-1+1 = j := sub_add_cancel j 1
  apply four_slots
  refine ⟨?_,?_,?_,?_⟩
  · intro b
    cases b
    · exact ⟨((i,some j,0),2),rfl⟩
    exact ⟨((i,some (j-1),1),1),by
      change endArm i (j-1+1) 0 true = _
      rw [u]⟩
  · intro b
    cases b
    · exact ⟨((i,some j,1),0),rfl⟩
    exact ⟨((i,some j,0),1),rfl⟩
  · intro b
    cases b
    · exact ⟨((i,some (j-1),2),1),by
      change endArm i (j-1+1) 2 false = _
      rw [u]⟩
    exact ⟨((i,some j,2),2),rfl⟩
  intro b
  cases b
  · exact ⟨((i,some j,2),0),rfl⟩
  exact ⟨((i,some j,1),2),rfl⟩

theorem floorCode.onto (h : Surjective s) : Surjective (floorCode s) := by
  rintro ⟨⟨i,k|⟨j,k⟩⟩,b⟩
  · exact outside h i k b
  exact inside s i j k b

def floorMatch [Fintype I] (h : Surjective s) :
    (StripFace I × Fin 3) ≃ (StripWall I × Bool) :=
  Equiv.ofBijective (floorCode s)
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨floorCode.onto h,by
      simp [StripFace,StripWall,InSpot,BandPort,Fintype.card_sum,Fintype.card_prod]
      omega⟩)
end Frontier

end Xinghan.Plane
