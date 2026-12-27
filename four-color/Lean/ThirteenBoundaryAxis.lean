import ThirteenBoundaryRoot

/-! 在每一行中取 AB 与 DC，或 AC 与 DB。两种选择都覆盖全部顶点。 -/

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


open Crossing Ordered Xinghan.Joint.Stream
variable {S : List (V → Color)}

variable {i₀ : Bool} {L₀ R₀ : List V}

variable {δ : Bits G v x l c} {η : Bits G v x l c'} {ξ : Bits G v x l c''}
variable {run : StarRun P Q R j p₀ q₀}

open Xinghan.Joint.Shore Pulse

def innerInk : Bool → Bool → Ink
  | false,false => B
  | false,true => C
  | true,false => C
  | true,true => B

noncomputable def Panel.axis (P : Panel G v x l f c) (σ : Bits G v x l c)
    (k : Bool) (a : V) :=
  if Two (P.start σ) (f A) (f (innerInk k false)) a then false else true

theorem Panel.axis_read (P : Panel G v x l f c) (σ : Bits G v x l c)
    (k i : Bool) (a : V) :
    P.axis σ k a = i ↔ Two (P.start σ) (f (innerInk k i)) (f (outerInk i)) a := by
  have h := has_palette P.chart P.pair
  have u := h.cover (P.start σ a)
  obtain ⟨_,ac,ad,bc,bd,cd,_,_,_,_⟩ := h
  have ab := (has_palette P.chart P.pair).ab
  cases k <;> cases i <;> simp [axis,innerInk,outerInk,Two] <;> grind only

theorem Panel.axis_outer (P : Panel G v x l f c) (σ : Bits G v x l c)
    (k i : Bool) (m : P.start σ a = f (outerInk i)) : P.axis σ k a = i :=
  (P.axis_read σ _ _ _).mpr (.inr m)

theorem Panel.axis_inner (P : Panel G v x l f c) (σ : Bits G v x l c)
    (k i : Bool) (m : P.start σ a = f (innerInk k i)) : P.axis σ k a = i :=
  (P.axis_read σ _ _ _).mpr (.inl m)

theorem Panel.control_off (P : Panel G v x l f c) (j : K G v x l c)
    (i : Seat) : ¬ P.onBit j (x i) := by
  intro g
  unfold onBit at g
  rw [tag_pin _ _ (show lanePin x l _ from .inr ⟨i,rfl⟩)] at g
  cases g

end Xinghan.Joint
