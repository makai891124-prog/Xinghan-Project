import FourteenDiamondReadRead

/-! 两份读数若只允许来自两种旧色的点变动，整张三角面都不能变。 -/

namespace Xinghan.Joint.DiamondRead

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

open TightSlots (tightAt)
open PulseField (turnSum)
open Area (add_faces)

open FanWinding (core hit across piece)
variable {L : V → Time}

open SharedTruth (sample)
open TenSlices (frame signs)
open IndependentFields (member)
variable {α β γ δ : Color} {f₀ f₁ f₂ : V → Color}

open JointSlots (ac ad frame3)
open Xinghan.Kempe (Two Link paint paint_in paint_out flip swap_proper component_closed)

def same3 (f g : V → Color) (x y z : V) :=
  f x = g x ∧ f y = g y ∧ f z = g z

def restricted (f g : V → Color) (α β : Color) :=
  ∀ x, f x ≠ g x → f x = α ∨ f x = β

theorem bounds : cA ≠ cC ∧ cA ≠ cD ∧ cC ≠ cD := by
  simp [cA,cC,cD]

theorem from_one (b : pattern f₀ x y z) (c : pattern f₁ x y z)
    (u : f₀ x = f₁ x ∨ f₀ y = f₁ y ∨ f₀ z = f₁ z) : same3 f₀ f₁ x y z := by
  have h := bounds
  unfold pattern at *
  unfold same3
  grind only

theorem rigidity (b : pattern f₀ x y z) (c : pattern f₁ x y z)
    (t : restricted f₀ f₁ α β) : same3 f₀ f₁ x y z := by
  apply from_one b c
  have a := t x
  have d := t y
  have e := t z
  have h := bounds
  unfold pattern at b c
  grind only

theorem two_colors (e : tri G x y z) (h : frame3 (grid G l Y Z ρ) N x y z i₀)
    (b : sample G l Y Z ρ i₀ p q) (c : sample G l Y Z ρ i₀ r t)
    (u : restricted (pair p q) (pair r t) α β) : same3 (pair p q) (pair r t) x y z :=
  rigidity (together e b h) (together e c h) u

inductive joined (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (i : Time) (p q : V → Bool) : (V → Bool) → (V → Bool) → Prop
  | start : sample G l Y Z ρ i p q → joined G l Y Z ρ i p q p q
  | step {r t u w : V → Bool} {α β : Color} :
    joined G l Y Z ρ i p q r t → sample G l Y Z ρ i r t → sample G l Y Z ρ i u w →
    restricted (pair r t) (pair u w) α β → joined G l Y Z ρ i p q u w

theorem locked (e : tri G x y z) (h : frame3 (grid G l Y Z ρ) N x y z i₀)
    (u : joined G l Y Z ρ i₀ p q r t) : same3 (pair p q) (pair r t) x y z := by
  induction u with
  | start => exact ⟨rfl,rfl,rfl⟩
  | step _ b c k ih =>
    have g := two_colors e h b c k
    exact ⟨ih.1.trans g.1,ih.2.1.trans g.2.1,ih.2.2.trans g.2.2⟩

end Xinghan.Joint.DiamondRead
