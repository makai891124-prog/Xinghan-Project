import ThirteenVisibleTransition

/-! 交接点的两条 BC 邻边都在表内时，必有一条无法抵消的 AD 边。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


def Panel.liveGate (P : Panel G v x l f c) (j : K G v x l c) (fs : List (Face V)) (a : V) :=
  ∃ b, P.current j fs a b ≠ 0

def Panel.tableGate (P : Panel G v x l f c) (j : K G v x l c) (fs : List (Face V)) (a : V) :=
  ¬P.onBit j a ∧ (∃ u, P.onBit j u ∧ Support.touches fs a u) ∧
    ∃ w, ¬P.onBit j w ∧ (P.frame w).bc ∧ Support.touches fs a w

theorem Panel.tableGate.active (p : P.tableGate j fs z)
    (mini : Surgery.minimum (cut G v) x fs) (t : P.tightRows) (out : P.outBC j) :
    P.liveGate j fs z := by
  obtain ⟨off,⟨u,on,zu⟩,a,na,h,r⟩ := p
  have g : ¬sideAt fs (P.onBit j) z a := by
    rintro (m|⟨i,h',m⟩)
    · exact na m
    have ia := (cut G v).symm (m.at_corner mini.1).2.1
    exact (P.frame_good _).mp ((P.adjacent_row out h' ia).resolve_left na).1 h
  exact transition P.wheel mini (P.support_links t mini) off on zu g r

theorem Panel.current.turn_back (h : P.current j fs a b ≠ 0) : P.current j fs b a ≠ 0 := by
  unfold current at *
  have := flow_skew (Interface.trace fs (P.onBit j)) b a
  omega

theorem Panel.current.near (mini : Surgery.minimum (cut G v) x fs) (out : P.outBC j)
    (h : P.current j fs a b ≠ 0) : (cut G v).edge a b ∧ P.gateJ j a ∧ P.gateJ j b := by
  by_cases z : 0 < P.current j fs a b
  · exact Panel.current.gates mini out z
  have e : 0 < P.current j fs b a := by
    unfold current at *
    have := flow_skew (Interface.trace fs (P.onBit j)) b a
    omega
  obtain ⟨a,b,c⟩ := Panel.current.gates mini out e
  exact ⟨(cut G v).symm a,c,b⟩

theorem Panel.liveGate.gate (h : P.liveGate j fs a)
    (mini : Surgery.minimum (cut G v) x fs) (out : P.outBC j) : P.gateJ j a := by
  obtain ⟨_,w⟩ := h
  exact (Panel.current.near mini out w).2.1

end Xinghan.Joint
