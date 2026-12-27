import ThirteenFibreOnto

/-! 五步去向在可见表上与原图完全相同。可见表的每一行都沿用同一时间步。 -/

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

theorem Panel.focus_start_eq
    (k : matchOn fs (P.start σ) ((P.focused q r b₀).start σ₁)) :
    seenColor fs b₀ (P.start σ) = (P.focused q r b₀).start σ₁ :=
  Panel.focus_unique (P := P) q r
    ((P.focused q r b₀).space_spec.mp ((P.focused q r b₀).start_mem σ₁)).1 k

theorem Panel.focus_half_eq (bad : ¬DoubleUse G v)
    (k : matchOn fs (P.start σ) ((P.focused q r b₀).start σ₁)) :
    seenColor fs b₀ (P.half σ) = (P.focused q r b₀).half σ₁ := by
  let J := P.focused q r b₀
  exact Panel.focus_unique (P := P) q r
    (J.send_legal (P.focus_bad q bad) (J.space_spec.mp (J.start_mem σ₁)).1)
    (Panel.focus_half (P := P) (q := q) (r := r) k)

theorem Trio.focus_leads (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (k : matchOn fs (P.start σ) ((P.focused q r b₀).start σ₁)) :
    (P.focused q r b₀).leads (Q.focused q r b₀) σ₁ ↔ P.leads Q σ := by
  rw [Panel.leads,←Panel.focus_half_eq (P := P) (q := q) (r := r) bad k, focus_eq]
  have t := P.half_valid (P.all_live_of_bad bad σ)
  exact ⟨h.rot.focus_cell bad q ⟨t.1,fun a m => (t.2 a m).trans (h.ab a m).symm⟩,
    fun e _ _ => congrFun e _⟩

end Xinghan.Joint
