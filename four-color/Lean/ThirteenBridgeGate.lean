import ThirteenBridgeSplice

/-! 区分临时接根与真实的内外邻点。唯一辅助边 ps 在 A 端有另一条真实的五圈边 pq。 -/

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

def Panel.nearJ (P : Panel G v x l f c) (j : K G v x l c) (a : V) :=
  ¬P.onBit j a ∧ ∃ z, P.onBit j z ∧ (cut G v).edge a z

def Panel.gateJ (P : Panel G v x l f c) (j : K G v x l c) (a : V) :=
  P.nearJ j a ∧ ∃ z, ¬P.onBit j z ∧ (P.frame z).bc ∧ (cut G v).edge a z

theorem Panel.nearJ.outer (m : P.nearJ j a) (o : P.outBC j) (σ : Bits G v x l c) (k : Bool) :
    P.start σ a = f (outerInk (P.axis σ k a)) := by
  obtain ⟨n,z,t,r⟩ := m
  exact P.not_inside o t ((cut G v).symm r) n σ k

theorem Panel.nearJ.agree (m : P.nearJ j a) (h : P.agreeNear j σ τ) :
    P.start σ a = P.start τ a := h a m.1 m.2

theorem Panel.exterior_gate (P : Panel G v x l f c) (o : P.outBC j) (m : P.nearJ j a)
    (off : ¬P.onBit j z) (c₀ : P.start τ z = f (innerInk k r₀))
    (n : (joinedGraph G v x).edge a z) : P.gateJ j a := by
  have bc : (P.frame z).bc := by
    cases k <;> cases r₀
    · exact .inl ⟨τ,c₀⟩
    · exact .inr ⟨τ,c₀⟩
    · exact .inr ⟨τ,c₀⟩
    exact .inl ⟨τ,c₀⟩
  have q₀ := Twin.chart_of_same P.chart (valid (pin := lanePin x l) P.proper τ).2.1
  rcases n with n|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ⟨m,z,off,bc,n⟩
  · exact ⟨m,x q,P.control_off j q,.inl ⟨τ,q₀.read q⟩,P.wheel.edge p⟩
  obtain ⟨_,z,t,e⟩ := m
  have d := ((P.adjacent_row o t ((cut G v).symm e)).resolve_left (P.control_off j s)).1
  exact ((P.frame_good _).mp d (.inr ⟨τ,q₀.read s⟩)).elim
end Xinghan.Joint
