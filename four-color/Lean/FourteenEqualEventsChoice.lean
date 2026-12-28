import FourteenEqualEventsParity

/-! 严格多数直接选。恰好半数时按同一张事件图的方向标定来选。一处没有多数又不是两个半数的读数单独保留。 -/

namespace Xinghan.Joint.EqualEvents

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

variable {u₁ w₁ z₁ : Event V} {ψ : Event V → Int} {es : List (Edge (Event V))}

def evenField (G : Graph V) (A : Time → V → Color → Int) (N : Int) (ψ : Event V → Int) :=
  ∀ u w, link G A N u w → 2 ∣ changeBit u w - (ψ w - ψ u)

def choose (A : Time → V → Color → Int) (N : Int) (ψ : Event V → Int) (u : Event V) :=
  N < 2 * A u.day u.point u.tone ∨ (tie A N u ∧ ψ u % 2 = 0)

def forked (A : Time → V → Color → Int) (N : Int) (i : Time) (x : V) :=
  splitAt A N i x ∧ ¬∃ c d, c ≠ d ∧ 2 * A i x c = N ∧ 2 * A i x d = N

theorem some_choice (b : evenField G A N ψ) (e : ¬ forked A N i₀ x) :
    ∃ c, choose A N ψ (spot i₀ x c) := by
  by_cases g : splitAt A N i₀ x
  · obtain ⟨c,d,f,k,t⟩ := Classical.byContradiction (fun u => e ⟨g,u⟩)
    have l : link G A N (spot i₀ x c) (spot i₀ x d) :=
      ⟨k,t,.inl ⟨rfl,.inl ⟨rfl,f⟩⟩⟩
    obtain ⟨m,h⟩ := b _ _ l
    rw [show changeBit (spot i₀ x c) (spot i₀ x d) = 1 from by simp [changeBit,spot]] at h
    by_cases r : ψ (spot i₀ x c) % 2 = 0
    · exact ⟨c,.inr ⟨k,r⟩⟩
    exact ⟨d,.inr ⟨t,by omega⟩⟩
  refine Classical.byContradiction fun u => g (fun c => ?_)
  exact Int.le_of_not_gt fun h => u ⟨c,.inl h⟩

theorem half (h : choose A N ψ u₁) : N ≤ 2 * A u₁.day u₁.point u₁.tone :=
  h.elim Int.le_of_lt (fun e => Int.le_of_eq e.1.symm)

theorem clashBound (a : table G Y N A) (e : clash G u₁ w₁) :
    A u₁.day u₁.point u₁.tone + A w₁.day w₁.point w₁.tone ≤ N := by
  rcases e with ⟨u,⟨v,g⟩|⟨v,g⟩⟩
  · rw [u,v]
    exact PulseField.clash a _ _ g
  rw [u,g]
  exact a.separate _ _ _ v _

theorem forbid (a : table G Y N A) (b : evenField G A N ψ)
    (e : clash G u₁ w₁) (h : choose A N ψ u₁) (k : choose A N ψ w₁) : False := by
  have m := clashBound a e
  have g := half h
  have f := half k
  have l : link G A N u₁ w₁ :=
    ⟨by unfold tie; omega,by unfold tie; omega,.inl e⟩
  obtain ⟨r,t⟩ := b _ _ l
  rw [changeBit,ite_eq_left e.1] at t
  rcases h with h|⟨_,h⟩ <;> rcases k with k|⟨_,k⟩ <;> omega

end Xinghan.Joint.EqualEvents
