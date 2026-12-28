import FourteenPulseLoopResult

/-! 给每道切口独立赋权，可以读出同一闭路的加权穿越量。应用时取某一原顶点在该层有 B 半数的指示量。 -/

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

def measure (F : Time → Int) (u w : Event V) := dial (fun j => F j * flux j u w)

theorem measure_sum (F : Time → Int) (es : List (Edge (Event V))) :
    lineSum (measure F) es = dial (fun j => F j * lineSum (flux j) es) := by
  induction es with
  | nil =>
    change (0:Int) = dial (fun j => F j * 0)
    simp [dial]
    rfl
  | cons e l ih =>
    obtain ⟨u,w⟩ := e
    rw [line_cons,ih]
    simp only [line_cons,Int.mul_add]
    exact PulseMass.plus _ _ _

theorem common (k : Travel (link G A N) u₁ u₁ es)
    (h : lineSum lag es = 10 * α) (F : Time → Int) :
    lineSum (measure F) es = α * dial F := by
  rw [measure_sum]
  simp only [EventBudget.allCuts k h,Int.mul_comm _ α]
  exact SignedSum.factor _ _ _

theorem direct (e : carry u₁ w₁) (F : Time → Int) : measure F u₁ w₁ = -F w₁.day := by
  have i : u₁.day ≠ w₁.day := by rw [e.1]; exact EqualEvents.diff _
  have h (j) : F j * flux j u₁ w₁ = if j = w₁.day then -F j else 0 := by
    rw [flux,ite_eq_right i,ite_eq_left e.1]
    by_cases g : j = w₁.day
    · simp [g]
    simp [g,Ne.symm g]
  simp only [measure,h]
  unfold dial
  rw [SignCube.sum_single (show (List.finRange 10).Nodup by decide) (List.mem_finRange w₁.day)]
  · simp
  intro j _ ne
  simp [ne]

theorem inverse (e : carry w₁ u₁) (F : Time → Int) : measure F u₁ w₁ = F u₁.day := by
  have f : u₁.day ≠ w₁.day := by rw [e.1]; exact Ne.symm (EqualEvents.diff _)
  have b := (TimeTrace.plus e).1
  have r : w₁.day ≠ u₁.day + 1 := by
    intro z
    rw [lag,ite_eq_right f,ite_eq_left z] at b
    omega
  have h (j) : F j * flux j u₁ w₁ = if j = u₁.day then F j else 0 := by
    rw [flux,ite_eq_right f,ite_eq_right r]
    by_cases g : j = u₁.day
    · simp [g]
    simp [g,Ne.symm g]
  simp only [measure,h]
  unfold dial
  rw [SignCube.sum_single (show (List.finRange 10).Nodup by decide) (List.mem_finRange u₁.day)]
  · simp
  intro j _ ne
  simp [ne]

theorem lateral (e : u₁.day = w₁.day) (F : Time → Int) : measure F u₁ w₁ = 0 := by
  simp [measure,flux,e,dial]
  rfl

end Xinghan.Joint.SoloClock
