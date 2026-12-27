import ThirteenInterfaceFive

/-! 同时选定所有响应，或每行都能找出五个不同的交接点。 -/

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

def Panel.allFixed (P : Panel G v x l f c) (j : K G v x l c) (fs : List (Face V)) :=
  ∀ U, P.edgePort j fs U → P.fixedMate j fs U

theorem Panel.fixed_or_five (P : Panel G v x l f c)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (out : P.outBC j) :
    P.allFixed j fs ∨ ∀ σ, P.fiveGates j σ := by
  by_cases m : P.allFixed j fs
  · exact .inl m
  unfold allFixed at m
  obtain ⟨U,n⟩ := not_forall.mp m
  exact .inr (Panel.moves.five (Classical.not_imp.mp n) mini fill t out)

theorem Panel.four_fixed (P : Panel G v x l f c)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (out : P.outBC j) (small : P.fourGates j) :
    P.allFixed j fs :=
  (P.fixed_or_five mini fill t out).resolve_right fun h => (h (fun _ => false)).large small

def Panel.globalBC (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (fs : List (Face V)) :=
  P.syncBC Q R fs ∧ ∀ j, P.outBC j → P.allFixed j fs ∨ ∀ σ, P.fiveGates j σ

theorem Panel.global_of_sync (mini : Surgery.minimum (cut G v) x fs)
    (fill : TriangleSpan (cut G v).edge) (m : P.syncBC Q R fs) : P.globalBC Q R fs :=
  ⟨m,fun _ => P.fixed_or_five mini fill m.1.1.1.2.1⟩

theorem Trio.three_global (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) (fill : TriangleSpan (cut G v).edge) :
    ∃ ts, Surgery.minimum (cut G v) x ts ∧
      (P.globalBC Q R ts ∨ Q.globalBC R P ts ∨ R.globalBC P Q ts) := by
  obtain ⟨ts,mini,e⟩ := h.three_sync bad surf fill
  refine ⟨ts,mini,?_⟩
  exact e.imp (Panel.global_of_sync mini fill)
    (Or.imp (Panel.global_of_sync mini fill) (Panel.global_of_sync mini fill))
end Xinghan.Joint
