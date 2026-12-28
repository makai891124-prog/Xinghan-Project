import FourteenPulseLoopDeep

/-! 对任意非空联合方向组，必有三色分歧格，或者有一条内部负闭路穿过十层的每一道切口。每条负闭路都有整数时差约束。 -/

namespace Xinghan.Joint.PulseLoop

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

open EqualEvents (Event spot tie link clash carry changeBit forked)
variable {u₁ w₁ z₁ : Event V} {ψ : Event V → Int} {es : List (Edge (Event V))}

variable {K : (V → Bool) → (V → Bool) → Prop} {η : Seat → Bool}

open SharedTruth (date happens sample spread Chain nextDay)
variable {T : Chain V} {n₀ m₀ : Nat}

open TimeTrace (lag)
variable {s₁ : List (Edge (Event V))} {α : Int}

open EventBudget (flux crossing stays)
variable {i₄ : Time}

structure windingCycle (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (u : Event V) (es : List (Edge (Event V))) (k : Int) : Prop where
  circuit : EqualEvents.cycle G (grid G l Y Z ρ) (mass G l Y Z ρ) u es
  inside : ∀ e ∈ es, e.1.point ∈ l ∧ interior Y Z e.1.point ∧
    e.2.point ∈ l ∧ interior Y Z e.2.point
  nonzero : k ≠ 0
  total : lineSum lag es = 10 * k
  cuts : ∀ j, lineSum (flux j) es = k
  size : 15 ≤ es.length ∧ (stays u.point es ∨ 17 ≤ es.length)
  overturn : ∀ T, spread G l Y Z ρ T → ∀ n : Nat, u.day = date n → es.length ≤ n →
    ∃ m : Nat, (m : Int) = n + lineSum lag es ∧ u.day = date m ∧
      (happens (T m).1 (T m).2 u ↔ ¬happens (T n).1 (T n).2 u)

theorem wind (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (m : 0 < mass (cut G v) l Y Z ρ)
    (h : EqualEvents.cycle (cut G v) (grid (cut G v) l Y Z ρ)
      (mass (cut G v) l Y Z ρ) u₁ es) :
    ∃ k, windingCycle (cut G v) l Y Z ρ u₁ es k := by
  have b := TenSlices.assemble n w d a m
  have g := TenSlices.uniform n w d a ρ
  obtain ⟨T,f⟩ := SharedTruth.exists_run n w d a ρ m
  obtain ⟨j,e,p⟩ := TimeTrace.multiple f g h
  refine ⟨j,h,?_,e,p,EventBudget.allCuts h.1 p,EventBudget.minimum h.1 p e,?_⟩
  · intro r i
    have y := all h.1 r i
    have s := deep b g a y.1
    exact ⟨s.1,s.2,deep b g a y.2.1⟩
  exact fun _ t _ i u => TimeTrace.complement t g h i u

def diffuse (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool) :=
  ∃ i x, x ∈ l ∧ interior Y Z x ∧
    forked (grid G l Y Z ρ) (mass G l Y Z ρ) i x ∧
    ∀ c b : Color, ∃ e, e ≠ c ∧ e ≠ b ∧ InsideSplit.option G l Y Z ρ i x e

theorem either (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (m : 0 < mass (cut G v) l Y Z ρ)
    (s : Surface (cut G v).edge Y fs) :
    diffuse (cut G v) l Y Z ρ ∨ ∃ u es k, windingCycle (cut G v) l Y Z ρ u es k := by
  have b := TenSlices.assemble n w d a m
  have g := TenSlices.uniform n w d a ρ
  by_cases e : ∃ i x, forked (grid (cut G v) l Y Z ρ) (mass (cut G v) l Y Z ρ) i x
  · obtain ⟨i,x,f⟩ := e
    have y := deepSplit b g a f.1
    exact .inl ⟨i,x,y.1,y.2,f,three b f⟩
  obtain ⟨u,p,h⟩ := EqualEvents.required b s (fun i x k => e ⟨i,x,k⟩)
  exact .inr ⟨u,p,wind n w d a m h⟩

end Xinghan.Joint.PulseLoop
