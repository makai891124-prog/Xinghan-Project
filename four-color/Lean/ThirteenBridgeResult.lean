import ThirteenBridgeUniform

/-! 在同一行的两个分组之间改配，至少要有三个不同的同色接点。接回三块情形。 -/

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

def Panel.synchronized (P : Panel G v x l f c) (j : K G v x l c) (fs : List (Face V)) :=
  ∀ σ, P.narrowGates j σ → ∀ U, P.edgePort j fs U →
    ∃ W, ∀ τ, P.agreeNear j σ τ → ∀ k, P.mates j fs τ k U W

theorem Panel.sync (P : Panel G v x l f c) (mini : Surgery.minimum (cut G v) x fs)
    (t : P.tightRows) (out : P.outBC j) : P.synchronized j fs := by
  intro σ small U p
  obtain ⟨W,h⟩ := p.has_mate mini t out σ false
  exact ⟨W,fun _ g => h.stays mini t out small g⟩

def Panel.syncBC (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (fs : List (Face V)) :=
  P.routedBC Q R fs ∧ ∀ j, P.outBC j → P.synchronized j fs

theorem Panel.make_sync (mini : Surgery.minimum (cut G v) x fs) (m : P.routedBC Q R fs) :
    P.syncBC Q R fs :=
  ⟨m,fun _ => P.sync mini m.1.1.2.1⟩

theorem Trio.three_sync (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) (fill : TriangleSpan (cut G v).edge) :
    ∃ ts, Surgery.minimum (cut G v) x ts ∧
      (P.syncBC Q R ts ∨ Q.syncBC R P ts ∨ R.syncBC P Q ts) := by
  obtain ⟨ts,mini,e⟩ := h.three_routed bad surf fill
  refine ⟨ts,mini,?_⟩
  exact e.imp (Panel.make_sync mini) (Or.imp (Panel.make_sync mini) (Panel.make_sync mini))
end Xinghan.Joint
