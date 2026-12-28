import FourteenFourBeatLock

/-! 两份投影所需的真实根路同时成立。第一位报告只有第三点二可以额外作根，第二位报告只有第三点四可以。 -/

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

open AgreeSwitch (flipAt)

theorem firstPin (n : Supports G l) (b : sample G l Y Z ρ i₀ p q)
    (j : x ∈ l) (z : fixedAt G l Y Z ρ i₀ x) :
    (∃ k, patch G p (p x) x (frame Y i₀ k)) ∨
      patch G p (p x) x (frame Z i₀ .r) := by
  let L := patch G p (p x) x
  let r := flipAt L q
  refine Classical.byContradiction fun e => ?_
  have d (k) : ¬ L (frame Y i₀ k) := fun t => e (.inl ⟨k,t⟩)
  have g : ¬ L (frame Z i₀ .r) := fun t => e (.inr t)
  have y : state G (frame Y i₀) p r := by
    have y : trace (frame Y i₀) r = trace (frame Y i₀) q := by
      funext k
      simp [trace,r,flipAt,d]
    exact ⟨b.2.2.1.left,y.trans b.2.2.1.right,LongChain.change b.2.2.1.ok _ _⟩
  have c : phase (frame Z i₀) p r = phase (frame Z i₀) p q := by
    have e₂ : r (frame Z i₀ .r) = q (frame Z i₀ .r) := by simp [r,flipAt,g]
    funext k
    cases k <;> simp [phase,e₂]
  have t : sample G l Y Z ρ i₀ p r := ⟨b.1,TwinField.preserve n j b.2.1,y,c.trans b.2.2.2⟩
  have g' := (z _ _ _ _ b t).mp rfl
  have m : L x := .start rfl
  simp [r,flipAt,m] at g'

theorem twoPaths (n : Supports G l) (b : sample G l Y Z ρ i₀ p q)
    (j : x ∈ l) (f : fringe G Y Z) (a : alternating (grid G l Y Z ρ) N x) :
    ((∃ k, patch G p (p x) x (frame Y i₀ k)) ∨ patch G p (p x) x (frame Z i₀ .r)) ∧
    ((∃ k, patch G q (q x) x (frame Y i₀ k)) ∨ patch G q (q x) x (frame Z i₀ .t)) := by
  have z : fixedAt G l Y Z ρ i₀ x := fun _ _ _ _ => locked a
  exact ⟨firstPin n b j z,secondPin n b j f z⟩

end Xinghan.Joint.FourBeat
