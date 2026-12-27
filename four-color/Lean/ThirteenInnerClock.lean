import ThirteenInnerTime

/-! 实际五步操作的四相读数及其任意回返。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}


open Xinghan.Shadow.Seat
open Xinghan.Kempe (Link Two Walk)

variable {θ : Bool}


variable {k : K G v x l c} {y : Joined V} {ts : List (Joined V)}

variable {m : K G v x l c'} {β γ : Bool}


noncomputable def Panel.rounds (P : Panel G v x l f c) (d : V → Color) : Nat → V → Color
  | 0 => d
  | n + 1 => P.send (P.rounds d n)

def Panel.isDial (P : Panel G v x l f c) (a : V) :=
  ∀ d, P.legal d → P.fourPhase a (P.send d) = (P.fourPhase a d + 1) % 4

theorem Panel.round_read (P : Panel G v x l f c) (bad : ¬DoubleUse G v)
    (step : P.isDial a) (d : V → Color) (r : P.legal d) (n : Nat) :
    P.legal (P.rounds d n) ∧
    P.fourPhase a (P.rounds d n) = (P.fourPhase a d + n) % 4 := by
  induction n with
  | zero =>
    simp only [rounds,Nat.add_zero,Nat.mod_eq_of_lt (P.phase_lt a d)]
    exact ⟨r,trivial⟩
  | succ n ih =>
    rw [rounds]
    refine ⟨P.send_legal bad ih.1,?_⟩
    rw [step _ ih.1,ih.2]
    omega

theorem Panel.four_divides (P : Panel G v x l f c) (bad : ¬DoubleUse G v)
    (step : P.isDial a) {d : V → Color} (r : P.legal d) {n : Nat}
    (closed : P.rounds d n = d) : 4 ∣ n := by
  have h := (P.round_read bad step d r n).2
  rw [closed] at h
  omega

def Panel.fourClock (P : Panel G v x l f c) :=
  ∃ k a, a ∈ l ∧ P.onBit k a ∧ (P.frame a).bc ∧ P.allFlip k ∧ P.isDial a ∧
    ∀ d, P.legal d → ∀ n, P.rounds d n = d → 4 ∣ n

theorem Trio.clock_of_star (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) (fill : TriangleSpan (cut G v).edge)
    (s : P.starFork Q R fs) : P.fourClock := by
  obtain ⟨k,a,m,t,bc,f⟩ := h.fixed_control bad surf fill s
  have y := h.phase_advance s f t bc
  exact ⟨k,a,m,t,bc,f,y,fun _ r _ => P.four_divides bad y r⟩

theorem Trio.three_clock (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) (fill : TriangleSpan (cut G v).edge) :
    (P.starFork Q R fs ∧ P.fourClock) ∨
    (Q.starFork R P fs ∧ Q.fourClock) ∨ (R.starFork P Q fs ∧ R.fourClock) := by
  rcases h.three_stars bad surf with t|t|t
  · exact .inl ⟨t,h.clock_of_star bad surf fill t⟩
  · exact .inr (.inl ⟨t,h.rot.clock_of_star bad surf fill t⟩)
  exact .inr (.inr ⟨t,h.rot.rot.clock_of_star bad surf fill t⟩)
end Xinghan.Joint
