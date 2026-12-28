import FourteenSoloClockTrip

/-! 将五组三边连成一条恰有十五个不同事件的闭路。每组三边一次反号，总反号为奇数。 -/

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

def circle (x : V) (i : Time) :=
  triple x (i+2+2+2+2) ++ triple x (i+2+2+2) ++ triple x (i+2+2) ++ triple x (i+2) ++ triple x i

theorem size (x : V) (i : Time) : (circle x i).length = 15 := rfl

theorem returns (i : Time) : i+2+2+2+2+2 = i := by
  apply Fin.ext
  simp only [Fin.val_add]
  change (((((((((i.val+2)%10)+2)%10)+2)%10)+2)%10)+2)%10 = i.val
  omega

theorem distinct (x : V) (i : Time) : ((circle x i).map Prod.fst).Nodup := by
  simp [circle,triple,spot,start,Event.mk.injEq,returns,cD,cC,cB,Fin.ext_iff,Fin.val_add]
  <;> omega

theorem onePoint (x : V) (i : Time) : stays x (circle x i) := by
  have h (j) : stays x (triple x j) := by
    intro e k
    rcases List.mem_cons.mp k with rfl|k
    · exact ⟨rfl,rfl⟩
    rcases List.mem_cons.mp k with rfl|k
    · exact ⟨rfl,rfl⟩
    have e₀ := List.mem_singleton.mp k
    rw [e₀]
    exact ⟨rfl,rfl⟩
  intro e k
  simp only [circle,List.mem_append] at k
  rcases k with (((k|k)|k)|k)|k <;> exact h _ e k

theorem realize (a : table G Y N A) (r : alternating A N x) (t : cd A N x i₀) :
    EqualEvents.cycle G A N (start x i₀) (circle x i₀) := by
  obtain ⟨k₁,h₁⟩ := trip r a.pos G _ t
  obtain ⟨k₂,h₂⟩ := trip r a.pos G _ k₁
  obtain ⟨k₃,h₃⟩ := trip r a.pos G _ k₂
  obtain ⟨k₄,h₄⟩ := trip r a.pos G _ k₃
  obtain ⟨_,h₅⟩ := trip r a.pos G _ k₄
  rw [returns] at h₅
  refine ⟨((((h₅.join h₄).join h₃).join h₂).join h₁),distinct _ _,?_⟩
  simp only [circle,line_join,cost]
  decide

end Xinghan.Joint.SoloClock
