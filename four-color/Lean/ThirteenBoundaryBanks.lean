import ThirteenBoundaryAxis

/-! 外部的两种双色路分组都在五圈上给出零边值和。 -/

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

theorem Panel.rooted_axis (P : Panel G v x l f c) (σ : Bits G v x l c)
    (j : K G v x l c) (k : Bool) :
    Shore.rooted (joinedGraph G v x) (P.onBit j) x (P.axis σ k) := by
  have ch := Twin.chart_of_same P.chart (valid (pin := lanePin x l) P.proper σ).2.1
  have a : P.start σ (x p) = f A := ch.read p
  have b : P.start σ (x q) = f B := ch.read q
  have g : P.start σ (x r) = f A := ch.read r
  have m : P.start σ (x s) = f C := ch.read s
  have n : P.start σ (x t) = f D := ch.read t
  have ps : (joinedGraph G v x).edge (x p) (x s) :=
    .inr ⟨fun h => (has_palette P.chart P.pair).ac (a.symm.trans ((congrArg (P.start σ) h).trans m)),
      .inl ⟨rfl,rfl⟩⟩
  have r₀ := P.control_off j
  have borderEdge (i : Seat) : (joinedGraph G v x).edge (x i) (x (Shadow.next i)) :=
    .inl (P.wheel.edge i)
  have y := P.axis_outer σ k false a
  have w := P.axis_outer σ k false g
  cases k
  · have v₀ := P.axis_inner σ false false b
    have s₀ := P.axis_inner σ false true m
    have t₀ := P.axis_outer σ false true n
    exact .inr ⟨region.join (borderEdge p) (r₀ p) (r₀ q) (y.trans v₀.symm),
      region.join (borderEdge q) (r₀ q) (r₀ r) (v₀.trans w.symm),
      region.join (borderEdge s) (r₀ s) (r₀ t) (s₀.trans t₀.symm)⟩
  have s₀ := P.axis_inner σ true false m
  have z₀ := region.join (borderEdge r) (r₀ r) (r₀ s) (w.trans s₀.symm)
  exact .inl ⟨(region.join ps (r₀ p) (r₀ s) (y.trans s₀.symm)).trans z₀.symm,z₀⟩

def Panel.bank (P : Panel G v x l f c) (j : K G v x l c) (σ : Bits G v x l c)
    (k : Bool) :=
  region (joinedGraph G v x) (P.onBit j) (P.axis σ k)

theorem Panel.outer_balance (P : Panel G v x l f c) (surf : Surface (cut G v).edge x fs)
    (j : K G v x l c) (σ : Bits G v x l c) (k : Bool) (M : V → Prop) (a b : V) :
    flux (belt fs (P.onBit j) M) (P.bank j σ k a) (P.bank j σ k b) +
      flux (belt fs (P.onBit j) (fun i => ¬M i)) (P.bank j σ k a) (P.bank j σ k b) = 0 :=
  (P.rooted_axis σ j k).balance surf (P.control_off j) (fun _ _ e => .inl e) M a b

end Xinghan.Joint
