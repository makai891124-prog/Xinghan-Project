import ThirteenBridgeChoose

/-! 在每一份实现中统一取四组双色树。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}

theorem Panel.off_outer (P : Panel G v x l f c) (out : P.outBC j)
    (col : P.start σ a = f (outerInk r₀)) : ¬P.onBit j a := by
  intro g
  cases r₀
  · exact (P.frame_good _).mp (.inl ⟨σ,col⟩) (out _ g).1
  exact (P.frame_good _).mp (.inr ⟨σ,col⟩) (out _ g).1

theorem Panel.layer_path (P : Panel G v x l f c) (t : P.tightRows)
    (m : a ∈ l) (n : b ∈ l) (p : P.start σ a = f (outerInk r₀))
    (q : P.start σ b = f (outerInk r₀)) (k : Bool) :
    Walk (joinedGraph G v x).edge
      (Two (P.start σ) (f (innerInk k r₀)) (f (outerInk r₀))) a b := by
  have g := (P.joined_forest t σ).1
  cases k <;> cases r₀
  · exact Fixed.stay_inside (g.origin.ab.join m n (.inl p) (.inl q))
      fun _ v => Or.symm v.ends
  · exact Fixed.stay_inside (g.origin.dc.join m n (.inl p) (.inl q))
      fun _ v => Or.symm v.ends
  · exact Fixed.stay_inside (g.joined.join m n (.inl p) (.inl q))
      fun _ v => Or.symm v.ends
  exact g.origin.bd.join m n (.inr p) (.inr q)

theorem Panel.bank.two (g : P.bank j σ k a b) (p : P.start σ a = f (outerInk r₀)) :
    Walk (joinedGraph G v x).edge
      (fun i => ¬P.onBit j i ∧ Two (P.start σ) (f (innerInk k r₀)) (f (outerInk r₀)) i) a b :=
  Fixed.stay_inside g fun _ w =>
    ⟨w.ends.1,(P.axis_read σ k _ _).mp (w.ends.2.trans (P.axis_outer σ k _ p))⟩

theorem Panel.bank_of_two (P : Panel G v x l f c)
    (p : P.start σ a = f (outerInk r₀)) (g : Walk (joinedGraph G v x).edge
      (fun i => ¬P.onBit j i ∧ Two (P.start σ) (f (innerInk k r₀)) (f (outerInk r₀)) i) a b) :
    P.bank j σ k a b :=
  Fixed.stay_inside g fun _ w =>
    ⟨w.ends.1,((P.axis_read σ k _ _).mpr w.ends.2).trans (P.axis_outer σ k _ p).symm⟩
end Xinghan.Joint
