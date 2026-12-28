import FourteenInsideSplitSource

/-! 若整盘无出口，每一个非空五位组都有至少两份完整实现。有奇数份时，必有一层的同一内点取遍至少三种颜色。 -/

namespace Xinghan.Joint.InsideSplit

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

open TenSlices (frame signs grid interior)
open IndependentFields (member)
open PulseField (peaks)

def option (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (i : Time) (x : V) (c : Color) :=
  ∃ p ∈ switchCube l, ∃ q ∈ switchCube l,
    live G (frame Y i) (frame Z i) (TenSlices.signs ρ i) p q ∧ (p x,q x) = c

theorem seen (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (i : Time) (x : V) (c : Color) :
    0 < grid G l Y Z ρ i x c ↔ option G l Y Z ρ i x c :=
  PulseMass.occurs G l (frame Y i) (frame Z i) (TenSlices.signs ρ i) (fun p q => (p x,q x) = c)

theorem lower (a : table G Y N A) (g : splitAt A N i₀ x) : 2 ≤ N := by
  have p := a.pos
  have s := a.sum i₀ x
  have u := g cA
  have v := g cB
  have w := g cC
  have b := g cD
  omega

theorem twice (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (m : 0 < mass (cut G v) l Y Z ρ)
    (s : Surface (cut G v).edge Y fs) :
    2 ≤ mass (cut G v) l Y Z ρ := by
  obtain ⟨_,_,_,_,_,g,_⟩ := TenSlices.diffuse n w d a m s
  exact lower (TenSlices.assemble n w d a m) g

theorem singleton (n : Supports (cut G v) l) (w : Wheel G v Y)
    (a : fringe (cut G v) Y Z) (m : mass (cut G v) l Y Z ρ = 1)
    (s : Surface (cut G v).edge Y fs) : DoubleUse G v := by
  refine Classical.byContradiction fun d => ?_
  have k := twice (ρ := ρ) n w d a (by omega) s
  omega

theorem three (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (m : 0 < mass (cut G v) l Y Z ρ)
    (s : Surface (cut G v).edge Y fs) (odd : ∀ j, mass (cut G v) l Y Z ρ ≠ 2 * j) :
    ∃ i x, x ∈ l ∧ interior Y Z x ∧
      ∀ c b : Color, ∃ k, k ≠ c ∧ k ≠ b ∧ option (cut G v) l Y Z ρ i x k := by
  obtain ⟨i,x,y,e,t,k,_⟩ := TenSlices.diffuse n w d a m s
  refine ⟨i,x,(n.2 x y e).1,t,?_⟩
  intro c b
  obtain ⟨z,u,v,f⟩ := PulseField.third (TenSlices.assemble n w d a m) k odd c b
  exact ⟨z,u,v,(seen _ _ _ _ _ _ _ _).mp f⟩

end Xinghan.Joint.InsideSplit
