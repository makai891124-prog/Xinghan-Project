import ThirteenInterfaceGlobal

/-! 一条能改配的对边，其两端都是实际交接点。五圈上的唯一候选由五圈邻点补足见证。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}

theorem Panel.moves.end_gates (h : P.moves j fs U)
    (mini : Surgery.minimum (cut G v) x fs) (out : P.outBC j) :
    P.gateJ j U.2.1 ∧ P.gateJ j U.2.2 := by
  obtain ⟨m,n⟩ := h.1.near mini.1
  by_cases y : outer x U.2.1 U.2.2
  · have e := h.1.side mini out y
    let σ : Bits G v x l c := fun _ => false
    have ch := Twin.chart_of_same P.chart (valid (pin := lanePin x l) P.proper σ).2.1
    exact ⟨⟨m,x s,P.control_off j s,.inr ⟨σ,ch.read s⟩,by rw [e]; exact (cut G v).symm (P.wheel.edge s)⟩,
      n,x q,P.control_off j q,.inl ⟨σ,ch.read q⟩,by rw [e]; exact P.wheel.edge p⟩
  obtain ⟨z,bc,off,f⟩ := h.away mini out y
  obtain ⟨zb,_,az⟩ := read_cyclic mini.1 f
  exact ⟨⟨m,z,off,bc,az⟩,n,z,off,bc,(cut G v).symm zb⟩

theorem Panel.edgePort.ends_differ (m : P.edgePort j fs U) (surf : Surface (cut G v).edge x fs)
    (σ : Bits G v x l c) : P.start σ U.2.1 ≠ P.start σ U.2.2 :=
  (valid (pin := lanePin x l) P.proper σ).1 _ _ (read_cyclic surf m.2.2.2).2.1

theorem Panel.mates.opposite (g : P.mates j fs σ k U W)
    (q : Surface (cut G v).edge x fs) (out : P.outBC j) :
    P.start σ U.2.1 = P.start σ W.2.2 ∧ P.start σ U.2.2 = P.start σ W.2.1 := by
  obtain ⟨p,r⟩ := g.1.near q
  obtain ⟨m,n⟩ := g.2.1.near q
  exact ⟨(p.outer out σ k).trans (Panel.bank.end_color g.2.2.2.2.2.2.1 n out).symm,
    (r.outer out σ k).trans (Panel.bank.end_color g.2.2.2.2.2.2.2 m out).symm⟩
end Xinghan.Joint
