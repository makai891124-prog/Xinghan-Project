import ThirteenHexagonRule

/-! 在同一组物理顶点上同时记录所有分组的回返规则。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible Hexagon

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


def Panel.sixRule (P : Panel G v x l f c) (j : K G v x l c) (fs : List (Face V)) :=
  let E := Interface.trace fs (P.onBit j)
  ∀ σ k, Hexagon.paired E (P.bank j σ k) ∧
    (¬P.allFixed j fs → Hexagon.small E ∨ Hexagon.few E → Hexagon.six E (P.axis σ k))

theorem Panel.six_rule (P : Panel G v x l f c)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (o : P.outBC j) : P.sixRule j fs := by
  intro σ k
  refine ⟨Panel.current.paired P mini t o σ k,?_⟩
  intro m b
  have h := (P.active_or_fixed mini fill t o).resolve_left m σ
  exact h.net k mini o (b.elim id (Hexagon.few.small_bound (P.trace_balanced _ mini.1)))

def Panel.ringBC (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (fs : List (Face V)) :=
  P.activeBC Q R fs ∧ ∀ j, P.outBC j → P.sixRule j fs

theorem Panel.ring_of_active (mini : Surgery.minimum (cut G v) x fs)
    (fill : TriangleSpan (cut G v).edge) (m : P.activeBC Q R fs) : P.ringBC Q R fs :=
  ⟨m,fun _ => P.six_rule mini fill m.1.1.1.1.1.1.2.1⟩

theorem Trio.three_ring (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) (fill : TriangleSpan (cut G v).edge) :
    ∃ ts, Surgery.minimum (cut G v) x ts ∧
      (P.ringBC Q R ts ∨ Q.ringBC R P ts ∨ R.ringBC P Q ts) := by
  obtain ⟨ts,mini,e⟩ := h.three_active bad surf fill
  refine ⟨ts,mini,?_⟩
  exact e.imp (Panel.ring_of_active mini fill)
    (Or.imp (Panel.ring_of_active mini fill) (Panel.ring_of_active mini fill))

end Xinghan.Joint
