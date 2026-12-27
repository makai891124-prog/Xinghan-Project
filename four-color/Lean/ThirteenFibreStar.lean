import ThirteenFibreControl

/-! 最短表上的触面序列逐项相等，去向标号也一致。 -/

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

theorem Trio.focus_star (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (m : P.byBit Q j p₀)
    (n : (P.focused q r b₀).byBit (Q.focused q r b₀) j₁ q₀) :
    (P.focused q r b₀).star j₁ fs = P.star j fs := by
  apply List.filter_congr
  rintro ⟨u,b,d⟩ t
  have a : Seen fs u := ⟨b,d,.inl t⟩
  have c : Seen fs b := ⟨d,u,.inr (.inr t)⟩
  have e : Seen fs d := ⟨u,b,.inr (.inl t)⟩
  apply Bool.eq_iff_iff.mpr
  constructor <;> intro w <;> apply decide_eq_true <;>
    simpa only [ Panel.touches,h.focus_control (r := r) (q := q) bad m n,a,c,e,true_and] using of_decide_eq_true w

theorem Trio.focus_label (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (m : P.byBit Q j p₀)
    (n : (P.focused q r b₀).byBit (Q.focused q r b₀) j₁ q₀)
    (t : (P.focused q r b₀).onBit j₁ a) : p₀ = q₀ := by
  let σ : Bits G v x l c := fun _ => p₀
  obtain ⟨s,b⟩ := P.focus_row q r b₀ σ
  have u := (h.focus_control (q := q) (r := r) bad m n).mp t
  exact (Panel.focus_value (P := P) (q := q) (r := r) b u.2 t).trans
    ((n s).mp ((h.focus_leads (q := q) (r := r) bad b).mpr ((m σ).mpr rfl)))

theorem Panel.focus_bc (q : Surgery.minimum (cut G v) x fs) (r : roster fs s₁)
    (h : Seen fs a) (e : ((P.focused q r b₀).frame a).bc) : (P.frame a).bc := by
  apply P.frame_bc.mpr
  simpa only [mask,focus_at h] using (P.focused q r b₀).frame_bc.mp e

end Xinghan.Joint
