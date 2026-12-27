import ThirteenBridgeJump

/-! 同一面若改配，旧搭档至少有一个端点失去原来的连通关系。 -/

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

theorem Panel.edgePort.near (q : Surface (cut G v).edge x fs) (p : P.edgePort j fs U) :
    P.nearJ j U.2.1 ∧ P.nearJ j U.2.2 := by
  obtain ⟨a,_,b⟩ := read_cyclic q p.2.2.2
  exact ⟨⟨p.2.1,U.1,p.1,(cut G v).symm a⟩,p.2.2.1,U.1,p.1,b⟩

theorem Panel.mates.rematch (g : P.mates j fs σ k U W)
    (a : P.bank j τ k' U.2.1 W.2.2) (b : P.bank j τ k' U.2.2 W.2.1) :
    P.mates j fs τ k' U W :=
  ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.1,a,b⟩

theorem Panel.mates.change (mini : Surgery.minimum (cut G v) x fs)
    (t : P.tightRows) (out : P.outBC j) (g : P.mates j fs σ k U W)
    (h : P.mates j fs τ k' U Z) (n : W ≠ Z) :
    P.jump j σ τ k k' U.2.1 W.2.2 ∨ P.jump j σ τ k k' U.2.2 W.2.1 := by
  obtain ⟨l,r⟩ := g.1.near mini.1
  obtain ⟨u,v⟩ := g.2.1.near mini.1
  by_cases a : P.bank j τ k' U.2.1 W.2.2
  · exact .inr ⟨r,u,g.2.2.2.2.2.2.2,fun b =>
      n ((g.rematch a b).unique mini t out h)⟩
  exact .inl ⟨l,v,g.2.2.2.2.2.2.1,a⟩

def Panel.narrowGates (P : Panel G v x l f c) (j : K G v x l c) (σ : Bits G v x l c) :=
  ∀ a b z, P.gateJ j a → P.gateJ j b → P.gateJ j z →
    P.start σ a = P.start σ b → P.start σ a = P.start σ z → a = b ∨ z = a ∨ z = b

theorem Panel.jump.wide (h : P.jump j σ τ k k' a b) (t : P.tightRows) (out : P.outBC j)
    (agree : P.agreeNear j σ τ) : ¬P.narrowGates j σ := by
  obtain ⟨n,g,m⟩ := h.gates t out
  obtain ⟨z,l,r,k,s,w⟩ := h.third t out agree
  exact fun v => (v _ _ _ g m k s w).elim n (fun q => q.elim l r)
end Xinghan.Joint
