import FourteenTightSlotsLabel

/-! 相邻两个三层分歧点的严格 D 多数不能在同一时刻开始。两处缺口相距两层，给出邻域到五圈的保边映射。 -/

namespace Xinghan.Joint.TightSlots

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

open NearSplit (regular skips hits other)
open TenSlices (grid)

open HalfWindow (half hole frequency)

theorem exclude (a : table G Y N A) (r : alternating A N x)
    (b : G.edge x y) (c : G.edge x z) (e : G.edge y z)
    (h : hole A N x y i₀) (k : hole A N x z j₀) :
    j₀ ≠ i₀ ∧ j₀ ≠ i₀+2+2 := by
  have u := two a r b h
  have v := (two a r c k).1
  constructor
  · intro f
    rw [f] at v
    exact PulseField.disjoint a e _ u.1 v
  intro f
  rw [f] at v
  exact PulseField.disjoint a e _ u.2 v

theorem adjacent (a : table G Y N A) (r : alternating A N x)
    (b : G.edge x y) (c : G.edge x z) (e : G.edge y z)
    (h : hole A N x y i₀) (k : hole A N x z j₀) :
    j₀ = i₀+2 ∨ i₀ = j₀+2 := by
  have u := exclude a r b c e h k
  have v := exclude a r c b (G.symm e) k h
  rcases around a r ((h _).mpr rfl).1 ((k _).mpr rfl).1 with t|t|t|t|t
  · exact False.elim (u.1 t)
  · exact .inl t
  · exact .inr t
  · exact False.elim (u.2 t)
  exact False.elim (v.2 t)

def tightAt (G : Graph V) (A : Time → V → Color → Int) (N : Int) (x y : V) :=
  G.edge x y ∧ regular A N y ∧ frequency A N y = 3

theorem pick (a : table G Y N A) (r : alternating A N x)
    (t : tightAt G A N x y) : ∃ i, hole A N x y i :=
  HalfWindow.hole_of_two a r t.1 ((HalfWindow.tight a r t.1 t.2.1).mp t.2.2)

theorem unique (h : hole A N x y i₀) (k : hole A N x y j₀) : i₀ = j₀ :=
  (k _).mp ((h _).mpr rfl)

theorem circle (a : table G Y N A) (r : alternating A N x) :
    ∃ label : V → Time, (∀ y, tightAt G A N x y → hole A N x y (label y)) ∧
    (∀ y z, tightAt G A N x y → tightAt G A N x z → G.edge y z →
      label z = label y + 2 ∨ label y = label z + 2) := by
  have p (y : V) : ∃ i, tightAt G A N x y → hole A N x y i := by
    by_cases g : tightAt G A N x y
    · obtain ⟨i,h⟩ := pick a r g
      exact ⟨i,fun _ => h⟩
    exact ⟨0,fun e => False.elim (g e)⟩
  let f (y) := Classical.choose (p y)
  have t (y) : tightAt G A N x y → hole A N x y (f y) := Classical.choose_spec (p y)
  exact ⟨f,t,fun y z h k e => adjacent a r h.1 k.1 e (t y h) (t z k)⟩

end Xinghan.Joint.TightSlots
