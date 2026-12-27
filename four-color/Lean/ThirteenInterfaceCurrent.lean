import ThirteenInterfaceOne

/-! 剩余有向边的两端同时接到分量内外。 -/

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

noncomputable def Panel.current (P : Panel G v x l f c) (j : K G v x l c)
    (fs : List (Face V)) := flow (Interface.trace fs (P.onBit j))

theorem Panel.moves.live_edge (p : P.moves j fs U) (q : Surgery.minimum (cut G v) x fs) :
    0 < P.current j fs U.2.1 U.2.2 := by
  refine forward_pos (mem_belt.mpr ⟨_,p.1.2.2.2,p.1.1,trivial,p.1.2.1,p.1.2.2.1⟩) ?_
  intro h
  obtain ⟨z,w,v,_⟩ := mem_belt.mp h
  exact p.2 (p.1.back_fixed q v w)

theorem Panel.edge_bc (P : Panel G v x l f c) (t : P.nearJ j a) (r : P.nearJ j b)
    (out : P.outBC j) (ab : (cut G v).edge a b)
    (az : (cut G v).edge a z) (bz : (cut G v).edge b z) : (P.frame z).bc := by
  apply P.frame_bc.mpr
  apply Classical.byContradiction
  intro no
  let σ : Bits G v x l c := fun _ => false
  have := P.ad_two (t.ad out) σ
  have := P.ad_two (r.ad out) σ
  have := P.ad_two no σ
  have good := (valid (pin := lanePin x l) P.proper σ).1
  have : P.start σ a ≠ P.start σ b := good _ _ ab
  have : P.start σ a ≠ P.start σ z := good _ _ az
  have : P.start σ b ≠ P.start σ z := good _ _ bz
  grind only

theorem Panel.current.gates (mini : Surgery.minimum (cut G v) x fs) (out : P.outBC j)
    (pos : 0 < P.current j fs a b) :
    (cut G v).edge a b ∧ P.gateJ j a ∧ P.gateJ j b := by
  obtain ⟨m,n⟩ := (exposed P.wheel mini).mp pos
  obtain ⟨u,f,i,_,ha,hb⟩ := mem_belt.mp m
  have p₀ : P.edgePort j fs (u,a,b) := ⟨i,ha,hb,f⟩
  obtain ⟨p₁,q₁⟩ := p₀.near mini.1
  have ab := (read_cyclic mini.1 f).2.1
  refine ⟨ab,?_⟩
  by_cases r₀ : outer x a b
  · have e : (a,b) = (x t,x p) := p₀.side mini out r₀
    let σ : Bits G v x l c := fun _ => false
    have ch := Twin.chart_of_same P.chart (valid (pin := lanePin x l) P.proper σ).2.1
    exact ⟨⟨p₁,x s,P.control_off j s,.inr ⟨σ,ch.read s⟩,
      by rw [(Prod.mk.inj e).1]; exact (cut G v).symm (P.wheel.edge s)⟩,
      q₁,x q,P.control_off j q,.inl ⟨σ,ch.read q⟩,by rw [(Prod.mk.inj e).2]; exact P.wheel.edge p⟩
  obtain ⟨z,_,g⟩ := opposite_third P.wheel mini f r₀
  obtain ⟨zb,_,az⟩ := read_cyclic mini.1 g
  have bz := (cut G v).symm zb
  have bc := P.edge_bc p₁ q₁ out ab az bz
  have k : ¬P.onBit j z := fun w => n (mem_belt.mpr ⟨z,g,w,trivial,hb,ha⟩)
  exact ⟨⟨p₁,z,k,bc,az⟩,q₁,z,k,bc,bz⟩
end Xinghan.Joint
