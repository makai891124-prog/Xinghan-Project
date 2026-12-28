import FourteenSoloClockResult

/-! 若单点负闭路存在，真实轨道在该点每两步两位同时反转，最小正周期恰为四。 -/

namespace Xinghan.Joint.FourBeat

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

open Xinghan.Ten (dial dial_one)
open PulseLoop (windingCycle)

open SoloClock (ab cd alternating)

theorem supported (k : sample G l Y Z ρ i₀ p q) (x : V) :
    0 < grid G l Y Z ρ i₀ x (p x,q x) :=
  (InsideSplit.seen _ _ _ _ _ _ _ _).mpr ⟨p,k.1,q,k.2.1,k.2.2,rfl⟩

theorem same (h : ab (grid G l Y Z ρ) N x i₀) (k : sample G l Y Z ρ i₀ p q) :
    p x = q x := by
  have e := supported k x
  cases a : p x <;> cases b : q x <;> rw [a,b] at e
  · change 0 < grid G l Y Z ρ i₀ x cC at e
    rw [h.2.2.1] at e
    omega
  · change 0 < grid G l Y Z ρ i₀ x cD at e
    rw [h.2.2.2] at e
    omega

theorem different (h : cd (grid G l Y Z ρ) N x i₀) (k : sample G l Y Z ρ i₀ p q) :
    p x ≠ q x := by
  have e := supported k x
  intro t
  rw [t] at e
  cases b : q x <;> rw [b] at e
  · change 0 < grid G l Y Z ρ i₀ x cA at e
    rw [h.1] at e
    omega
  change 0 < grid G l Y Z ρ i₀ x cB at e
  rw [h.2.1] at e
  omega

theorem turn (a : alternating (grid G l Y Z ρ) N x)
    (h : sample G l Y Z ρ (i₀+1) p q) (k : sample G l Y Z ρ i₀ q r) :
    r x = (!p x) := by
  rcases a i₀ with ⟨u,v⟩|⟨u,v⟩
  · rw [← same u k]
    exact SquareTurn.off (different v h)
  rw [same v h]
  exact SquareTurn.off (different u k)

def read (T : Chain V) (x : V) (n : Nat) := ((T n).1 x,(T n).2 x)

theorem half (a : alternating (grid G l Y Z ρ) N x) (k : spread G l Y Z ρ T) (n : Nat) :
    (T (n+1)).2 x = (! (T n).1 x) := by
  have h := k.valid n
  have t := k.valid (n+1)
  rw [k.same] at t
  rw [nextDay n] at h
  exact turn a h t

end Xinghan.Joint.FourBeat
