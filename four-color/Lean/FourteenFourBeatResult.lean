import FourteenFourBeatAvoid

/-! 单点负闭路的空间后果。在同一份着色里同时追踪两份零区报告，每条零区根路只能通向一对相邻外圈点，不能通向另一个孤立根。 -/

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

theorem zeros (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (b : sample (cut G v) l Y Z ρ i₀ p q)
    (j : x ∈ l) (f : alternating (grid (cut G v) l Y Z ρ) N x) :
    (p x = false → patch (cut G v) p false x (frame Y i₀ .r) ∨
      patch (cut G v) p false x (frame Y i₀ .s)) ∧
    (q x = false → patch (cut G v) q false x (frame Y i₀ .p) ∨
      patch (cut G v) q false x (frame Y i₀ .t)) := by
  obtain ⟨u,t⟩ := twoPaths n b j a f
  obtain ⟨_,_,g,_,h⟩ := RimPhase.boundary (TenSlices.fringeAt a i₀) b.2.2.1
  constructor
  · intro i
    rw [i] at u
    rcases u with ⟨m,e⟩|e
    · have k : beyond .p m = false := (congrFun b.2.2.1.left m).symm.trans (show p (frame Y i₀ m) = false from CrossBalance.apart e)
      cases m with
      | p => exact False.elim (other n w d a b j f e)
      | q => contradiction
      | r => exact .inl e
      | s => exact .inr e
      | t => contradiction
    exact False.elim (Bool.false_ne_true ((CrossBalance.apart e).symm.trans g))
  intro i
  rw [i] at t
  rcases t with ⟨m,e⟩|e
  · have k : beyond .r m = false := (congrFun b.2.2.1.right m).symm.trans (show q (frame Y i₀ m) = false from CrossBalance.apart e)
    cases m with
    | p => exact .inl e
    | q => contradiction
    | r => exact False.elim (misses n w d a b j f e)
    | s => contradiction
    | t => exact .inr e
  exact False.elim (Bool.false_ne_true ((CrossBalance.apart e).symm.trans h))

theorem actual (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (m : 0 < mass (cut G v) l Y Z ρ)
    (h : windingCycle (cut G v) l Y Z ρ u₁ es α) (s : stays x es)
    (k : spread (cut G v) l Y Z ρ T) (i : Nat) :
    read T x (i+4) = read T x i ∧ read T x (i+10) ≠ read T x i := by
  have f := (SoloClock.solo (TenSlices.assemble n w d a m) h s).2.2
  refine ⟨(period f k i).1,?_⟩
  rw [ten f k,read]
  simp

end Xinghan.Joint.FourBeat
