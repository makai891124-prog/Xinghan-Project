import FourteenSoloClockMeasure

/-! 同一点的对半事件有一个显式局部标定。切口权补上跨时刻的差之后，同层两次互斥必定贡献一次反号。 -/

namespace Xinghan.Joint.SoloClock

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

noncomputable def gate (A : Time → V → Color → Int) (N : Int) (x : V) (i : Time) :=
  mark (2 * A i x cB = N)

noncomputable def corr (A : Time → V → Color → Int) (N : Int) (u : Event V) :=
  if u.tone = cD then (0 : Int) else if u.tone = cB then 1 else
    if u.tone = cC then 1 + gate A N u.point u.day else mark (2 * A u.day u.point cD = N)

theorem up (a : table G Y N A) (h : tie A N u₁) (e : carry u₁ w₁) :
    corr A N w₁ - corr A N u₁ = gate A N w₁.point w₁.day := by
  have k := a.start u₁.day u₁.point
  unfold tie at h
  rcases e with ⟨i,j,⟨u,w⟩|⟨u,w⟩⟩
  · rw [u,k] at h
    simp [corr,gate,mark,i,← j,u,w,cB,cD] at h ⊢
    simp [h]
  simp [corr,w,u,cB,cC,cD]
  omega

theorem side (a : table G Y N A) (h : tie A N u₁) (k : tie A N w₁)
    (i : u₁.day = w₁.day) (j : u₁.point = w₁.point) (e : u₁.tone ≠ w₁.tone) :
    (corr A N w₁ - corr A N u₁) % 2 = 1 := by
  have p := a.pos
  have s := a.sum w₁.day w₁.point
  have v := a.nn w₁.day w₁.point cA
  have x := a.nn w₁.day w₁.point cB
  have y := a.nn w₁.day w₁.point cC
  have z := a.nn w₁.day w₁.point cD
  unfold tie at h k
  rw [i,j] at h
  unfold corr gate mark
  rw [i,j]
  have ab : cA ≠ cB := by decide
  have ac : cA ≠ cC := by decide
  have ad : cA ≠ cD := by decide
  have bc : cB ≠ cC := by decide
  have bd : cB ≠ cD := by decide
  have cd : cC ≠ cD := by decide
  have u := PulseField.colors u₁.tone
  have w := PulseField.colors w₁.tone
  grind only

end Xinghan.Joint.SoloClock
