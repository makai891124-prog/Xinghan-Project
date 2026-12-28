import FourteenSharedTruthCount

/-! 同层冲突的两个半数事件在每一份真实着色上互为补集，跨层交接在选定的相邻两份记录中则真值相同。 -/

namespace Xinghan.Joint.SharedTruth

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

theorem horizontal (b : sample G l Y Z ρ u₁.day p q) (e : clash G u₁ w₁)
    (k : tie (grid G l Y Z ρ) N u₁) (h : tie (grid G l Y Z ρ) N w₁)
    (z : TenSlices.size G l Y Z ρ u₁.day = N) :
    happens p q u₁ ↔ ¬ happens p q w₁ := by
  unfold tie at k h
  rw [← e.1] at h
  apply one (B := fun p q => happens p q u₁) (C := fun p q => happens p q w₁)
      (fun _ _ c => conflict c.1 e) _ b.1 b.2.1 b.2.2
  change grid G l Y Z ρ u₁.day u₁.point u₁.tone +
    grid G l Y Z ρ u₁.day w₁.point w₁.tone = TenSlices.size G l Y Z ρ u₁.day
  omega

theorem vertical (a : carry u₁ w₁) (k : track p q r) :
    happens q r u₁ ↔ happens p q w₁ := by
  unfold happens
  rcases a.2 with ⟨i,⟨e,f⟩|⟨e,f⟩⟩ <;> rw [i,e,f]
  · exact (PulseMass.links k _).1.symm
  exact (PulseMass.links k _).2.symm

theorem full (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (ρ : Seat → Bool)
    (m : 0 < mass (cut G v) l Y Z ρ) (i : Time) :
    ∃ p q, sample (cut G v) l Y Z ρ i p q := by
  rw [← TenSlices.uniform n w d a ρ i] at m
  obtain ⟨p,u,q,f,t⟩ := (PulseMass.positive _ _ _ _ _).mp m
  exact ⟨p,q,u,f,t⟩

theorem step (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (k : sample (cut G v) l Y Z ρ (i₀+1) p q) :
    let r := PhaseMass.move (cut G v) l (frame Y (i₀+1)) q p
    sample (cut G v) l Y Z ρ i₀ q r ∧ track p q r := by
  obtain ⟨u,t,h,z⟩ := k
  obtain ⟨e,f⟩ := PhaseMass.same n (TenSlices.view w _) d h t
  have b := RimPhase.step (TenSlices.fringeAt a _) h f
  rw [TenSlices.step] at e
  rw [TenSlices.step,z,TenSlices.signStep] at b
  exact ⟨⟨t,PhaseMass.inside _ _ _ u,e,b⟩,f⟩

end Xinghan.Joint.SharedTruth
