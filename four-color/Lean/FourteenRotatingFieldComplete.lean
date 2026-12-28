import FourteenRotatingFieldBound

/-! 每个支撑半平面可以补成同一目标象限，保留分簇后取并。 -/

namespace Xinghan.Joint.RotatingField

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open DoubleControl (permit recover kept observe)
variable {X F I R : Type} {A B : X → Prop} {S : V → X → Prop}
  {p q : X} {f : V → Color} {H : F → X → R × R} {t₀ : R}

variable [LE R] {j : F} {a b : R}

def walls (H : F → X → R × R) (A : X → Prop) (a : Color)
    (θ : I → F) (r : I → R) :=
  ∀ x, A x ↔ ∀ i, half a.1 (r i) (H (θ i) x).1

theorem from_walls {θ : I → F} {r : I → R} (u : bounded H A) (m : walls H A α θ r) :
    ∃ φ : I → Frame F R,
      (∀ i, (φ i).1 = θ i ∧ (φ i).2.1 = r i) ∧ observe (sheet H α) φ = A := by
  have t (i) : ∃ b, ∀ x, A x → half α.2 b (H (θ i) x).2 := by
    obtain ⟨_,b,y⟩ := one u α (θ i)
    exact ⟨b,fun x e => (y x e).2⟩
  refine ⟨fun i => (θ i,r i,Classical.choose (t i)),fun _ => ⟨rfl,rfl⟩,?_⟩
  funext x
  exact propext ⟨fun h => (m x).mpr fun i => (h i).1,
    fun h i => ⟨(m x).mp h i,Classical.choose_spec (t i) x h⟩⟩

theorem recoverable {θ : I → F} {r : I → R} (u : bounded H A) (m : walls H A α θ r) :
    recover (sheet H α) A = A := by
  obtain ⟨φ,_,j⟩ := from_walls u m
  rw [← j]
  exact DoubleControl.resolved_by _ _

theorem pieces {J : Type} {S : J → X → Prop}
    (u : ∀ j, bounded H (S j))
    (m : ∀ j, ∃ (θ : I → F) (r : I → R), walls H (S j) α θ r) :
    (fun x => ∃ j, recover (sheet H α) (S j) x) = (fun x => ∃ j, S j x) := by
  apply DoubleControl.grouped
  intro j
  obtain ⟨θ,r,y⟩ := m j
  exact recoverable (u j) y

theorem whole {θ : I → F} {r : I → R} (u : bounded H A) (m : walls H A α θ r)
    (e : permit (sheet H α) A = permit (sheet H α) B) (k : recover (sheet H α) B = B) :
    A = B := (DoubleControl.point_iff (recoverable u m) k).mp e

end Xinghan.Joint.RotatingField
