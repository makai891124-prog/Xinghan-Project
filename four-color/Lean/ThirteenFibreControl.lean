import ThirteenFibreDisc

/-! 从五步去向恢复整个控制分量。比较两份初始实现时，每个被控制的顶点恰以去向相同为取色相同的条件。 -/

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

theorem Panel.byBit.read (m : P.byBit Q j p₀) (u : P.onBit j a)
    (σ τ : Bits G v x l c) :
    P.start σ a = P.start τ a ↔ (P.leads Q σ ↔ P.leads Q τ) := by
  rw [P.at_tag u, m σ, m τ]
  cases p₀ <;> simp

theorem Panel.byBit.detect (m : P.byBit Q j p₀)
    (h : ∀ σ τ, P.start σ a = P.start τ a → (P.leads Q σ ↔ P.leads Q τ)) :
    P.onBit j a := by
  let σ : Bits G v x l c := fun _ => p₀
  apply (P.flip_at_tag σ j a).mp
  intro e
  have k := (m _).mp ((h _ _ e).mp ((m σ).mpr rfl))
  simp [σ,toggleAt,ReturnOrder.set_at] at k

theorem Trio.focus_control (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (m : P.byBit Q j p₀)
    (n : (P.focused q r b₀).byBit (Q.focused q r b₀) j₁ q₀) :
    (P.focused q r b₀).onBit j₁ a ↔ Seen fs a ∧ P.onBit j a := by
  constructor
  · intro u
    have y := (r.2 _).mp ((P.focused q r b₀).bit_inside u)
    refine ⟨y,m.detect ?_⟩
    intro σ τ e
    obtain ⟨s,b⟩ := P.focus_row q r b₀ σ
    obtain ⟨t,d⟩ := P.focus_row q r b₀ τ
    rw [←h.focus_leads (q := q) (r := r) bad b,←h.focus_leads (q := q) (r := r) bad d,
      ←n.read u,←b _ y,←d _ y]
    exact e
  rintro ⟨y,u⟩
  apply n.detect
  intro s t e
  obtain ⟨σ,b⟩ := h.row_onto bad q r s
  obtain ⟨τ,d⟩ := h.row_onto bad q r t
  rw [h.focus_leads (q := q) (r := r) bad b,h.focus_leads (q := q) (r := r) bad d,
    ←m.read u,b _ y,d _ y]
  exact e

end Xinghan.Joint
