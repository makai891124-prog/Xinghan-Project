import RimProbeStarLoop

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

def lockB := pentCode (false,true)

def swapFirst : Hue ≃ Hue :=
  perm6 q1 q0 q2 q3 (palette q1 q0 q2 q3) ⟨rfl,rfl,rfl,rfl⟩

theorem SealedDisk.repeated (z : SealedDisk E p T) :
    bothWays T p (bothEnds E p) lockB (swapLast ∘ lockB) := by
  have f : swapFirst ∘ (five_vals q0 q1 q2 q1 q3) = lockB := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
  have g : swapFirst ∘ (five_vals q0 q1 q3 q1 q2) = swapLast ∘ lockB := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
  have q := z.tint swapFirst z.half_loop
  rwa [f,g] at q

theorem SealedDisk.edge_return (z : SealedDisk E p T) :
    ∃ F : (V → Hue) → V → Hue, Injective F ∧
      ∀ f ∈ T, f ∘ p = lockB → F f ∈ T ∧ F f ∘ p = lockB ∧
        ∀ v, bothEnds E p v → F f v = swapLast (f v) := by
  obtain ⟨G,i,r⟩ := z.repeated.1
  refine ⟨fun f => swapLast ∘ G f,?_,fun f m e => ?_⟩
  · intro g h t
    exact i (funext fun x => swapLast.injective (congrFun t x))
  obtain ⟨d,y,v⟩ := r _ m e
  have w : Involutive swapLast := by
    rintro ⟨_|_,_|_⟩ <;> rfl
  exact ⟨z.rename _ _ d,funext fun j => (congrArg swapLast (congrFun y j)).trans (w _),
    fun x h => congrArg swapLast (v x h)⟩

end Frontier

end Xinghan.Plane
