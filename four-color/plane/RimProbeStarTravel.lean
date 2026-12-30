import RimProbeStarSealed

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {b : Bool} {w : I → Hue} {s : Bool → ℤ}
variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T : Tables V} {f : V → Hue}

variable [Fintype I] {Z : I → Prop} {g : V → Hue}

variable {U B : V → Prop} {w₁ w₂ w₃ : I → Hue}

def closedAt (E : Finset (V × V)) (x : V) (v : V) := v = x ∨ viaEdges E x v

/-- The injection acts on full assignments and fixes the listed
    vertices on every row of the specified fibre. -/
def Travel (T : Tables V) (u : I → V) (U : V → Prop) (w₁ w₂ : I → Hue) : Prop :=
  ∃ F : (V → Hue) → V → Hue, Injective F ∧
    ∀ f ∈ T, f ∘ u = w₁ → F f ∈ T ∧ F f ∘ u = w₂ ∧ ∀ v, U v → F f v = f v

omit [LinearOrder I] [Fintype I] in
theorem Travel.trans (r : Travel T u U w₁ w₂) (s : Travel T u U w₂ w₃) :
    Travel T u U w₁ w₃ := by
  obtain ⟨F,i,t⟩ := r
  obtain ⟨G,j,q⟩ := s
  refine ⟨G ∘ F,j.comp i,fun f a b => ?_⟩
  obtain ⟨m,k,c⟩ := t f a b
  obtain ⟨m,k,d⟩ := q _ m k
  exact ⟨m,k,fun v e => (d v e).trans (c v e)⟩

omit [LinearOrder I] [Fintype I] in
theorem Travel.restrict (r : Travel T u U w₁ w₂) (b : ∀ v, B v → U v) :
    Travel T u B w₁ w₂ := by
  obtain ⟨F,i,t⟩ := r
  refine ⟨F,i,fun f a e => ?_⟩
  obtain ⟨m,k,c⟩ := t f a e
  exact ⟨m,k,fun v s => c v (b v s)⟩

theorem SealedDisk.travel (z : SealedDisk E u T) (t : twoPosts i j w)
    (s : otherArc i j Z) (c : ¬Z k) (l : (w k).1 = false) :
    Travel T u (closedAt E (u k)) w (untilAt false Z w) := by
  refine ⟨sideMove E u Z,(sideUndo E u Z).injective,fun f a e => ?_⟩
  obtain ⟨m,q,d⟩ := z.move t s c l a e
  refine ⟨m,q,?_⟩
  rintro v (rfl|e)
  · exact d.1.symm
  exact (d.2 v e).symm

end Frontier

end Xinghan.Plane
