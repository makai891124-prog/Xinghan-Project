import ThirteenReversePivot

/-! 把反向板的结论写回原有的五个位置和色名。 -/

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

variable (run : StarRun P Q R j p₀ q₀)
variable {δ : Bits G v x l c} {η : Bits G v x l c'}


abbrev Panel.priorBD (P : Panel G v x l f c) (σ : Bits G v x l c) (o d u : V) :=
  Link (cut G v).edge (P.backOne σ) (f D) (f B) o d ∧
    ∀ U : V → Prop, Walk (cut G v).edge
      (fun a => U a ∧ Two (P.backOne σ) (f D) (f B) a) o d → U u

def Panel.priorAC (P : Panel G v x l f c) (σ : Bits G v x l c) (z : V) :=
  Link (cut G v).edge (P.backOne σ) (f C) (f A) (x s) (x p) ∧
    ∀ U : V → Prop, Walk (cut G v).edge
      (fun a => U a ∧ Two (P.backOne σ) (f C) (f A) a) (x s) (x p) → U z

def Panel.priorSwap (P : Panel G v x l f c) (σ τ : Bits G v x l c) (u z d : V) :=
  P.priorAC σ z ∧ P.priorAC τ u ∧
  ((P.priorBD σ (x t) d u ∧ P.priorBD τ (x q) d z) ∨
   (P.priorBD σ (x q) d u ∧ P.priorBD τ (x t) d z))

theorem Panel.forced_back (P : Panel G v x l f c)
    (h : P.live δ) {ρ : P.revBits δ}
    (m : (P.reversePanel h).start ρ = P.backOne σ)
    (pivot : (P.reversePanel h).pivot ρ z) : P.priorAC σ z := by
  unfold Panel.priorAC
  rw [← m]
  exact pivot.2

theorem Panel.path_back (P : Panel G v x l f c)
    (h : P.live δ) {ρ : P.revBits δ} (m : (P.reversePanel h).start ρ = P.backOne σ)
    (p : (P.reversePanel h).funnel ρ a d u) : P.priorBD σ a d u := by
  unfold Panel.priorBD
  rw [← m]
  exact p

include run

theorem StarRun.prior_swap (lost : P.bothLost)
    (one : run.site fs u) (two : run.flip.site fs z)
    (only : P.onlyEdge σ τ u z) (flag : σ j = p₀) (other : τ j = q₀)
    (a : P.constant_neighbor u d D) (b : P.constant_neighbor z d D)
    (g : P.band j q₀ z) (k : P.band j p₀ u) : P.priorSwap σ τ u z d := by
  have h := P.all_live_of_bad run.bad σ
  obtain ⟨ρ,m⟩ := P.rev_has h h
  obtain ⟨π,n⟩ := P.rev_has h (P.all_live_of_bad run.bad τ)
  have c := run.flip.rev_pivot lost h two.1.1 g ρ m flag
  have e := run.rev_pivot lost h one.1.1 k π n other
  refine ⟨P.forced_back h m c,P.forced_back h n e,?_⟩
  rcases run.rev_exchange lost one two only flag a b g h m n with ⟨x,y,_⟩|⟨x,y,_⟩
  · exact .inl ⟨P.path_back h m x,P.path_back h n y⟩
  exact .inr ⟨P.path_back h m x,P.path_back h n y⟩

end Xinghan.Joint
