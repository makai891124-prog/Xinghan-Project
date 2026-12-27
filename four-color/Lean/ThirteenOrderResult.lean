import ThirteenOrderTransport

/-! 任意长度的逐位同读传递。两侧的见证行分别存在，位置对齐相同。 -/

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


open Crossing
variable {S : List (V → Color)}

open Ordered
variable {i₀ : Bool} {L₀ R₀ : List V}

variable {δ : Bits G v x l c} {η : Bits G v x l c'} {ξ : Bits G v x l c''}
variable {run : StarRun P Q R j p₀ q₀}

theorem StarRun.Sole.line_law (h : run.Sole u z) (rim : RimLaw (cut G v).edge x)
    (t : P.tightRows) (lost : P.bothLost) (fill : TriangleSpan (cut G v).edge)
    (left : Strip (cut G v) (P.fixedMark u) i₀ a L₀ b)
    (right : Strip (cut G v) (P.fixedMark z) i₀ a R₀ b)
    (η ε : Bits G v x l c') :
    ∃ ξ χ, P.onlyEdge (run.ι η) (run.ι' ξ) u z ∧ P.onlyEdge (run.κ' χ) (run.κ ε) u z ∧
      L₀.length = R₀.length ∧
      (∀ k (h₁ : k < (a :: L₀).length) (h₂ : k < (a :: R₀).length),
        run.transport u z η ε ξ χ (a :: L₀)[k] (a :: R₀)[k]) ∧
      Parallel (run.transport u z η ε ξ χ) (a :: L₀) (a :: R₀) := by
  obtain ⟨ξ,k⟩ := h.forward rim η
  obtain ⟨χ,g⟩ := h.backward rim ε
  obtain ⟨size,r⟩ := h.together rim t lost fill k g left right
  exact ⟨ξ,χ,k,g,size,r.pos,r⟩

end Xinghan.Joint
