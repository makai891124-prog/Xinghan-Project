import FourteenPulseMassEdges

/-! 由五步后的联合计数相等，反推沿途每一步恰好等重。保持在交接中等价的任意可观测事件，还能逐项相等。 -/

namespace Xinghan.Joint.PulseMass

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

theorem once (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (ρ : Seat → Bool) :
    mass (cut G v) l Y Z ρ = mass (cut G v) l (roll Y) (roll Z) (tick ρ) := by
  have h₁ := PhaseMass.forward n w d a ρ
  have a₁ := RimPhase.fringe_roll a
  have w₁ := wheel w
  have h₂ := PhaseMass.forward n w₁ d a₁ (tick ρ)
  have a₂ := RimPhase.fringe_roll a₁
  have w₂ := wheel w₁
  have h₃ := PhaseMass.forward n w₂ d a₂ (tick (tick ρ))
  have a₃ := RimPhase.fringe_roll a₂
  have w₃ := wheel w₂
  have h₄ := PhaseMass.forward n w₃ d a₃ (tick (tick (tick ρ)))
  have h₅ := PhaseMass.forward n (wheel w₃) d (RimPhase.fringe_roll a₃)
    (tick (tick (tick (tick ρ))))
  rw [PhaseSteps.five_roll,PhaseSteps.five_roll,five_tick,← PhaseMass.equal n w d a] at h₅
  omega

theorem inject (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (ρ : Seat → Bool)
    (h : ∀ p q r, track p q r → B p q → C q r) :
    count (cut G v) l Y Z ρ B ≤ count (cut G v) l (roll Y) (roll Z) (tick ρ) C := by
  unfold count
  rw [exchange (switchCube l) (switchCube l)]
  refine PhaseMass.mono fun q j => ?_
  have u := IndependentFields.reindex (cube_nodup n.1) (PhaseMass.twice (cut G v) l Y q)
    (fun _ => PhaseMass.inside (cut G v) Y q)
  rw [← u (fun r => mark (live (cut G v) (roll Y) (roll Z) (tick ρ) q r ∧ C q r))]
  refine PhaseMass.mono fun p _ => PhaseMass.up ?_
  rintro ⟨⟨b,rfl⟩,e⟩
  obtain ⟨f,g⟩ := PhaseMass.same n w d b j
  exact ⟨⟨f,RimPhase.step a b g⟩,h _ _ _ g e⟩

theorem carry (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (ρ : Seat → Bool)
    (h : ∀ p q r, track p q r → (B p q ↔ C q r)) :
    count (cut G v) l Y Z ρ B = count (cut G v) l (roll Y) (roll Z) (tick ρ) C := by
  have u := inject (B := B) (C := C) n w d a ρ (fun p q r k => (h p q r k).mp)
  have k := inject (B := fun p q => ¬B p q) (C := fun q r => ¬C q r)
    n w d a ρ (fun p q r t => (not_congr (h p q r t)).mp)
  have e := diff (cut G v) l Y Z ρ B
  have f := diff (cut G v) l (roll Y) (roll Z) (tick ρ) C
  rw [← once n w d a] at f
  omega

end Xinghan.Joint.PulseMass
