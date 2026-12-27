import ThirteenBoundaryShift

/-! 同一控制点的两个不同外邻点，任何一套外部层都不能把它们连起来。 -/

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

theorem Panel.bank_unique (P : Panel G v x l f c) (t : P.tightRows)
    (out : P.outBC j) (on : P.onBit j u) (ua : (cut G v).edge u a) (ub : (cut G v).edge u b)
    {k : Bool} (e : P.bank j σ k a b) : a = b := by
  let i := P.axis σ k a
  obtain ⟨τ,col,off⟩ := P.retarget out on σ k i
  have forest := (P.joined_forest t τ).2.2.2.2
  have b₀ := e.ends
  have a₀ := (Reduction.reverse_walk e).ends
  have m : P.start τ a = f (outerInk i) :=
    (off a a₀.1).trans (P.not_inside out on ua a₀.1 σ k)
  have n : P.start τ b = f (outerInk i) := by
    rw [off b b₀.1,P.not_inside out on ub b₀.1 σ k,b₀.2]
  apply unique_leg forest col (P.layer_shift k i) ⟨.inl ua,m⟩ ⟨.inl ub,n⟩
  refine Fixed.stay_inside e ?_
  intro y p
  have r := p.ends
  refine ⟨fun g => r.1 (g.symm ▸ on),?_⟩
  unfold Two
  rw [off y r.1]
  exact (P.axis_read σ k i y).mp r.2

theorem Panel.bank_unique_at (P : Panel G v x l f c) (t : P.tightRows)
    (out : P.outBC j) (on : P.onBit j u) (ua : (cut G v).edge u a) (ub : (cut G v).edge u b)
    {k : Bool} (m : P.bank j σ k d a) (n : P.bank j σ k d b) : a = b :=
  P.bank_unique t out on ua ub (region.trans (region.symm m) n)

end Xinghan.Joint
