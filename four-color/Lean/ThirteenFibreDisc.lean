import ThirteenFibrePass

/-! 表内的强三块结论沿用原图的大块次序，无需给原图另加三角形生成条件。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore LiftWalk TableCore Eliminate Disc Observed

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


variable {s₁ : List V} {b₀ d₀ d₂ : V → Color}

variable {σ₁ τ₁ : Bits (reduced G v fs) v x s₁ (seenColor fs b₀ c)}
variable {η₁ : Bits (reduced G v fs) v x s₁ (seenColor fs b₀ c')}
variable {j₁ : K (reduced G v fs) v x s₁ (seenColor fs b₀ c)}
variable {q : Surgery.minimum (cut G v) x fs} {r : roster fs s₁}

theorem Trio.exchange (h : Trio P Q R) : Trio P R Q where
  ab := h.ac
  ac := h.ab
  left := h.right
  right := h.left
  apart := h.apart.symm
  covers _ t := (h.covers _ t).imp_right Or.symm

theorem Trio.focus_disc (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (q : Surgery.minimum (cut G v) x fs) (r : roster fs s₁) (b₀ : V → Color)
    (t : P.tenFork Q R) :
    (P.focused q r b₀).discBC (Q.focused q r b₀) (R.focused q r b₀) fs := by
  obtain ⟨k,a|a|a⟩ := h.disc_projection bad q r b₀
  · exact a
  · have e := h.exchange.focus_pass bad q r b₀ t.1.2.2.2.1
    exact (k.left (Panel.pass_unique e a.ext.1.1.1.2.2.1)).elim
  have e := h.focus_pass bad q r b₀ t.1.2.2.1
  exact (k.right (Panel.pass_unique e a.ext.1.1.1.2.2.2.1)).elim

def Panel.byBit (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (j : K G v x l c) (b : Bool) := ∀ σ, P.leads Q σ ↔ σ j = b

end Xinghan.Joint
