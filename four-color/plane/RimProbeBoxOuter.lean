import RimProbeBoxTiles

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {I J : Type} {s : I → I} {i : I} {j : Fin 5}

def appears (s : I → I) (u : StripWall I × Bool) : Prop :=
  ∃ v, floorCode s v = u

lemma floorCode.outside (h : Surjective s) (i : I) :
    ∀ k b, appears s (endBase i k b) := by
  obtain ⟨l,u⟩ := h i
  apply belt_slots
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro b
    cases b
    · exact ⟨((i,some 0,0),0),rfl⟩
    exact ⟨((l,some 4,0),0),congrArg (fun a => endBase a 0 true) u⟩
  · intro b
    cases b
    · exact ⟨((i,some 1,0),0),rfl⟩
    exact ⟨((l,none,0),2),congrArg (fun a => endBase a 1 true) u⟩
  · intro b
    cases b
    · exact ⟨((i,some 2,0),0),rfl⟩
    exact ⟨((i,none,1),0),rfl⟩
  · intro b
    cases b
    · exact ⟨((i,some 3,0),0),rfl⟩
    exact ⟨((i,none,0),0),rfl⟩
  · intro b
    cases b
    · exact ⟨((i,none,0),1),rfl⟩
    exact ⟨((i,none,2),0),rfl⟩
  · intro b
    cases b
    · exact ⟨((i,none,1),1),rfl⟩
    exact ⟨((l,none,2),2),congrArg (fun a => endBase a 5 true) u⟩
  intro b
  cases b
  · exact ⟨((i,none,2),1),rfl⟩
  exact ⟨((i,none,1),2),rfl⟩
end Frontier

end Xinghan.Plane
