import ThirteenOrderTie

/-! 在同一张辅助图上同时使用 AB 与 DC，或 AC 与 BD。 -/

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

open Ordered
variable {i₀ : Bool} {L₀ R₀ : List V}

def outerInk : Bool → Ink
  | false => A
  | true => D

def Panel.mark (P : Panel G v x l f c) (σ : Bits G v x l c) (u : V) (i : Bool) :=
  P.outerSpoke σ u (outerInk i)

def Panel.layerAt (P : Panel G v x l f c) (σ : Bits G v x l c) (u z : V) :
    Bool → Bool → V → Prop
  | false,false => P.offEdge σ u z B A
  | false,true => P.offEdge σ z u C D
  | true,false => P.offEdge σ u z A C
  | true,true => P.offEdge σ u z B D

theorem Panel.layer_split (P : Panel G v x l f c) (k i : Bool)
    (h : P.layerAt σ u z k i a) (g : P.layerAt σ u z k (!i) a) : False := by
  cases k <;> cases i <;>
    rcases h.2.2 with e|e <;> rcases g.2.2 with t|t <;>
      exact nomatch P.chart.separate (e.symm.trans t)

theorem Panel.away_layer (P : Panel G v x l f c) (σ : Bits G v x l c) (u z : V) :
    (¬P.layerAt σ u z false false (x s)) ∧
    (¬P.layerAt σ u z false true (x p)) ∧
    (¬P.layerAt σ u z true true (x p)) := by
  have ok := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart ok.2.1
  have h : P.start σ (x p) = f A := ch.read p
  have m : P.start σ (x s) = f C := ch.read s
  refine ⟨?_,?_,?_⟩
  · rintro ⟨_,_,q|q⟩ <;> exact nomatch P.chart.separate (m.symm.trans q)
  · rintro ⟨_,_,q|q⟩ <;> exact nomatch P.chart.separate (h.symm.trans q)
  rintro ⟨_,_,q|q⟩ <;> exact nomatch P.chart.separate (h.symm.trans q)

end Xinghan.Joint
