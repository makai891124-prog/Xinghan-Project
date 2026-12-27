import ThirteenCrossPorts

/-! 当两份实现只交换一条边两端的 B 与 C，三套外部配对全部存在。 -/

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


open Crossing
variable {S : List (V → Color)}

def Panel.offEdge (P : Panel G v x l f c) (σ : Bits G v x l c)
    (u z : V) (L M : Ink) (a : V) :=
  a ≠ u ∧ a ≠ z ∧ Two (P.start σ) (f L) (f M) a

def Panel.outerSpoke (P : Panel G v x l f c) (σ : Bits G v x l c)
    (u : V) (M : Ink) := spokeAt (cut G v) (P.start σ) (f M) u

def Panel.outerPair (P : Panel G v x l f c) (σ : Bits G v x l c)
    (u z : V) (L M : Ink) :=
  pairs (cut G v) (P.offEdge σ u z L M) (P.outerSpoke σ u M) (P.outerSpoke σ z M)

theorem Panel.match_rows (P : Panel G v x l f c) (t : P.tightRows)
    {L M : Ink} {r₀ : V} (e : (cut G v).edge u z)
    (su : P.start σ u = f L) (tz : P.start τ z = f L)
    (sz : P.start σ z ≠ f L)
    (diff : (f L).1 ≠ (f M).1)
    (eq : ∀ a, P.start σ a ≠ P.start τ a ↔ a = u ∨ a = z)
    (r : ∀ ξ, rooted (cut G v) (Two (P.start ξ) (f L) (f M)) l [r₀]) :
    P.outerPair σ u z L M := by
  have su' : P.start σ u ≠ f M := fun x => diff (congrArg Prod.fst (su.symm.trans x))
  have other (ξ ψ : Bits G v x l c) (b) (h : P.start ξ b = f L) :
      P.start ψ b ≠ f M := by
    intro n
    have eq : (P.start ξ b).1 = (P.start ψ b).1 := rfl
    rw [h,n] at eq
    exact diff eq
  have sz' := other τ σ z tz
  have tu' := other σ τ u su
  have one (a) : P.offEdge σ u z L M a ↔ a ≠ u ∧ Two (P.start σ) (f L) (f M) a := by
    unfold offEdge Two
    grind only
  have two (a) : P.offEdge σ u z L M a ↔ a ≠ z ∧ Two (P.start τ) (f L) (f M) a := by
    have h := eq a
    unfold offEdge Two
    grind only
  have inn {a} (m : P.start σ a = f M) : P.offEdge σ u z L M a := by
    unfold offEdge Two
    grind only
  have ext : P.outerSpoke σ z M = P.outerSpoke τ z M := by
    funext a
    have h := eq a
    have tz' : P.start τ z ≠ f M := fun x => diff (congrArg Prod.fst (tz.symm.trans x))
    unfold outerSpoke spokeAt
    exact propext (by grind only)
  obtain ⟨mu,mz⟩ := P.finite.2 _ _ e
  constructor
  · intro a b
    rw [ext]
    exact unique_port (valid (pin := lanePin x l) P.proper τ).1 (t.2 τ).2.2.2
      (r τ) mz tz diff (P.finite.2 _ _ b.1).2 two (inn b.2)
  intro a b
  exact unique_port (valid (pin := lanePin x l) P.proper σ).1 (t.2 σ).2.2.2
    (r σ) mu su diff (P.finite.2 _ _ b.1).2 one (inn b.2)

end Xinghan.Joint
