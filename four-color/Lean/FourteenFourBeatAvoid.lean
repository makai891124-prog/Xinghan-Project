import FourteenFourBeatPins

/-! 在每份实现的第二位零区，交替点都不能落到下一次交接所用的孤立根区。用整份共享报告作筛选，能把同一限制传回第一位。 -/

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

theorem misses (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (b : sample (cut G v) l Y Z ρ i₀ p q)
    (j : x ∈ l) (f : alternating (grid (cut G v) l Y Z ρ) N x) :
    ¬patch (cut G v) q false x (frame Y i₀ .r) := by
  obtain ⟨i,rfl⟩ := SoloClock.prev i₀
  intro h
  have e : patch (cut G v) q false (frame Y (i+1) .r) x := reverse_walk h
  have u := SharedTruth.step n w d a b
  have z := turn f b u.1
  rw [PhaseMass.value _ _ _ _ j] at z
  simp [AgreeSwitch.flipAt,e] at z

theorem before (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (b : sample (cut G v) l Y Z ρ i₀ p q) :
    ∃ r, sample (cut G v) l Y Z ρ (i₀+1) r p := by
  have h := PulseMass.carry (B := fun _ q => q = p) (C := fun q _ => q = p)
    n (TenSlices.view w (i₀+1)) d (TenSlices.fringeAt a (i₀+1)) (TenSlices.signs ρ (i₀+1))
    (fun _ _ _ _ => Iff.rfl)
  rw [TenSlices.step,TenSlices.step,TenSlices.signStep] at h
  have m : 0 < count (cut G v) l (frame Y i₀) (frame Z i₀) (TenSlices.signs ρ i₀)
      (fun q _ => q = p) := (PulseMass.occurs _ _ _ _ _ _).mpr ⟨_,b.1,_,b.2.1,b.2.2,rfl⟩
  rw [← h] at m
  obtain ⟨r,u,s,v,k,g⟩ := (PulseMass.occurs _ _ _ _ _ _).mp m
  change s = p at g
  subst s
  exact ⟨r,u,v,k⟩

theorem other (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (b : sample (cut G v) l Y Z ρ i₀ p q)
    (j : x ∈ l) (f : alternating (grid (cut G v) l Y Z ρ) N x) :
    ¬patch (cut G v) p false x (frame Y i₀ .p) := by
  obtain ⟨r,k⟩ := before n w d a b
  have e := misses n w d a k j f
  rw [← TenSlices.step Y i₀]
  exact e

end Xinghan.Joint.FourBeat
