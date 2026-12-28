import FourteenTimeTraceFollow

/-! 负闭路不仅在时间轴上有非零绕数。每次从同一层的足够晚位置开始，真实着色在对应时差上的事件真值必定反转。 -/

namespace Xinghan.Joint.TimeTrace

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

theorem offset (u : Event V) (r : Nat) : ∃ n, r ≤ n ∧ u.day = date n := by
  refine ⟨10*r + 9*u.day.val,by omega,?_⟩
  apply Fin.ext
  change u.day.val = (9*(10*r + 9*u.day.val))%10
  omega

theorem complement (k : spread G l Y Z ρ T) (z : ∀ i, TenSlices.size G l Y Z ρ i = N)
    (h : EqualEvents.cycle G (grid G l Y Z ρ) N u₁ es)
    (i : u₁.day = date n₀) (e : es.length ≤ n₀) :
    ∃ m : Nat, (m : Int) = n₀ + lineSum lag es ∧ u₁.day = date m ∧
      (happens (T m).1 (T m).2 u₁ ↔ ¬happens (T n₀).1 (T n₀).2 u₁) := by
  obtain ⟨m,d,b,p⟩ := follow k z h.1 i e
  refine ⟨m,d,b,?_⟩
  have f : lineSum changeBit es % 2 ≠ 0 := fun o => h.2.2 (Int.dvd_of_emod_eq_zero o)
  by_cases x : happens (T m).1 (T m).2 u₁ <;>
    by_cases y : happens (T n₀).1 (T n₀).2 u₁ <;> simp [x,y,truth,mark] at p ⊢ <;> omega

theorem multiple (k : spread G l Y Z ρ T) (z : ∀ i, TenSlices.size G l Y Z ρ i = N)
    (h : EqualEvents.cycle G (grid G l Y Z ρ) N u₁ es) :
    ∃ j : Int, j ≠ 0 ∧ lineSum lag es = 10 * j := by
  obtain ⟨n,g,i⟩ := offset u₁ es.length
  obtain ⟨m,d,b,p⟩ := complement k z h i g
  have r : n ≠ m := by
    intro u
    subst m
    exact not_iff_self p.symm
  have t := congrArg Fin.val (i.symm.trans b)
  change (9*n)%10 = (9*m)%10 at t
  exact ⟨lineSum lag es / 10,by omega,by omega⟩

end Xinghan.Joint.TimeTrace
