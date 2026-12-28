import FourteenInsideSplitResult

/-! 负闭路判据只用模二权，不预设边权为反对称整数。用同一条返根路消掉公共段。 -/

namespace Xinghan.Joint.EqualEvents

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

variable {R₀ : X → X → Prop} {W₀ : X → X → Int}
  {H₁ : Time → V → Color → Prop} {g : Time → V → Color}
  {i₃ : Time}

theorem parity (symm : ∀ u z, R₀ u z → R₀ z u)
    (even : ∀ u es, Travel R₀ u u es → 2 ∣ lineSum W₀ es) :
    ∃ ψ : X → Int, ∀ u z, R₀ u z → 2 ∣ W₀ u z - (ψ z - ψ u) := by
  let route := fun u => Classical.choose (to_base R₀ u)
  have root (u) : Travel R₀ u (baseOf R₀ u) (route u) := Classical.choose_spec (to_base R₀ u)
  refine ⟨fun u => -lineSum W₀ (route u),fun u z e => ?_⟩
  obtain ⟨p,w,_⟩ := (root u).reverse (W := fun _ _ => 0) symm (fun _ _ => by decide)
  have k := even _ _ ((root u).join w)
  rw [base_same symm e] at w
  have h := even _ _ (.next e ((root z).join w))
  rw [line_join] at k
  rw [line_cons,line_join] at h
  obtain ⟨a,h⟩ := h
  obtain ⟨b,k⟩ := k
  exact ⟨a-b,by dsimp only; omega⟩

structure Event (V : Type) where
  day : Time
  point : V
  tone : Color

def spot (i : Time) (x : V) (c : Color) : Event V := ⟨i,x,c⟩

def tie (A : Time → V → Color → Int) (N : Int) (u : Event V) :=
  2 * A u.day u.point u.tone = N

def clash (G : Graph V) (u w : Event V) :=
  u.day = w.day ∧ ((u.point = w.point ∧ u.tone ≠ w.tone) ∨ (G.edge u.point w.point ∧ u.tone = w.tone))

def carry (u w : Event V) :=
  w.day = u.day + 1 ∧ u.point = w.point ∧
    ((u.tone = cD ∧ w.tone = cB) ∨ (u.tone = cB ∧ w.tone = cC))

def link (G : Graph V) (A : Time → V → Color → Int) (N : Int) (u w : Event V) :=
  tie A N u ∧ tie A N w ∧ (clash G u w ∨ carry u w ∨ carry w u)

def changeBit (u w : Event V) : Int := if u.day = w.day then 1 else 0

theorem symmetric (u w : Event V) (h : link G A N u w) : link G A N w u := by
  refine ⟨h.2.1,h.1,?_⟩
  rcases h.2.2 with g|g|g
  · left
    refine ⟨g.1.symm,?_⟩
    rcases g.2 with ⟨e,f⟩|⟨e,f⟩
    · exact .inl ⟨e.symm,Ne.symm f⟩
    exact .inr ⟨G.symm e,f.symm⟩
  · exact .inr (.inr g)
  exact .inr (.inl g)

theorem diff (i : Time) : i ≠ i + 1 := by
  intro e
  have f := congrArg Fin.val e
  rw [Fin.val_add] at f
  change i.val = (i.val + 1)%10 at f
  omega

end Xinghan.Joint.EqualEvents
