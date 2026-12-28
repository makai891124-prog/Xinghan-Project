import FourteenNearSplitPlace

/-! 把每层是否无严格多数、中心处于 AB 还是 CD 分开计数，得到邻点的奇数缺口恒等式。 -/

namespace Xinghan.Joint.NearSplit

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Fixed (Wheel pos)
open Xinghan.Shadow (atSeat next)
open Xinghan.Ten (Time Stamp outer recent Sparse Pair Triangle winding integer_lift)
open Xinghan.Flux (surface_iff)
open SquareTurn (compatible)
open Chambers (tri)
open TwinField (patch)
open TwinNumbers (beyond)
open OuterKernel (trace)
open RimPhase (state fringe phase roll tick track rooted)
open PhaseSteps (code wheel onward five_tick)
open SignedSum (acc mark change exchange marked)
open PhaseMass (mass)
open Xinghan.Fixed (switchCube cube_nodup)
variable {p q r t : V → Bool} {Z : Seat → V} {ρ τ : Seat → Bool}
  {i₁ i₂ : Seat} {i₀ j₀ : Time} {c₁ c₂ : Color} {N : Int}
  {A : Time → V → Color → Int} {f : Face V}

open PulseField (cA cB cC cD table quiet splitAt)
variable {B C : (V → Bool) → (V → Bool) → Prop} {X : Type} {s₀ : List X}
  {F H₀ : X → Int} {R : (V → Bool) → (V → Bool) → Int}

open PulseMass (count cell live)
open Xinghan.Fixed (turn)
open Xinghan.Shadow (back redo undo)

open PulseField (heavy)
open EqualEvents (forked)
open SoloClock (ab cd alternating)
open Xinghan.Ten (dial dial_one)
variable {i₃ i₄ j₁ j₂ : Time} {F P Q : Time → Int} {c₃ : Color}

noncomputable def skips (A : Time → V → Color → Int) (N : Int) (x y : V) (i : Time) :=
  mark (ab A N x i ∧ splitAt A N i y)

noncomputable def other (A : Time → V → Color → Int) (N : Int) (x y : V) (i : Time) :=
  mark (cd A N x i ∧ splitAt A N i y)

noncomputable def hits (A : Time → V → Color → Int) (N : Int) (y : V) (i : Time) :=
  mark (heavy A N y i)

theorem localCount (a : table G Y N A) (r : alternating A N x) (e : G.edge x y) (i : Time) :
    skips A N x y (i+2) + hits A N y i + hits A N y (i+2) = mark (ab A N x (i+2)) := by
  have t := (again a r i)
  unfold skips hits
  have p : ¬(heavy A N y i ∧ heavy A N y (i+2)) :=
    fun ⟨g,h⟩ => (PulseField.sparse a y i g).2 h
  have b : heavy A N y i → ab A N x (i+2) := fun g => t.mp (starts a r e g)
  have c : heavy A N y (i+2) → ab A N x (i+2) := fun g => starts a r e g
  by_cases h : ab A N x (i+2)
  · have m : splitAt A N (i+2) y ↔ ¬heavy A N y i ∧ ¬heavy A N y (i+2) := by
      refine ⟨fun u => ⟨?_,?_⟩,fun ⟨u,v⟩ z => ?_⟩
      · rw [heavy,PulseField.delayed a]
        have z := u cC
        omega
      · unfold heavy
        have z := u cD
        omega
      have g := a.separate (i+2) x y e cA
      have j := a.separate (i+2) x y e cB
      unfold heavy at u v
      rw [PulseField.delayed a] at u
      obtain ⟨l,l',_⟩ := h
      rcases PulseField.colors z with rfl|rfl|rfl|rfl <;> omega
    rw [m]
    by_cases g : heavy A N y i
    · have v : ¬heavy A N y (i+2) := fun j => p ⟨g,j⟩
      simp [mark,h,g,v]
    by_cases f : heavy A N y (i+2) <;> simp [mark,f,h,g]
  have v : ¬heavy A N y i := fun g => h (b g)
  have w : ¬heavy A N y (i+2) := fun g => h (c g)
  simp [mark,h,v,w]

end Xinghan.Joint.NearSplit
