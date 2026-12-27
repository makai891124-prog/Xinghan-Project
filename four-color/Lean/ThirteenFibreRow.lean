import ThirteenObservedResult

/-! 任意原始实现都在最短表上投下同组的一行。两行相合处，若同一可见点两边都有自由位，读数直接相同。 -/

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

theorem Panel.focus_row (P : Panel G v x l f c) (q : Surgery.minimum (cut G v) x fs)
    (r : roster fs s₁) (b₀ : V → Color) (σ : Bits G v x l c) :
    ∃ t, matchOn fs (P.start σ) ((P.focused q r b₀).start t) := by
  obtain ⟨p,g⟩ := P.space_spec.mp (P.start_mem σ)
  have m := (P.focused q r b₀).space_spec.mpr
    ⟨P.focus_legal q r b₀ p,(focus_eq _ _).mpr fun _ _ => congrFun g _⟩
  obtain ⟨t,e⟩ := (P.focused q r b₀).space_code m
  exact ⟨t,e ▸ focus_match fs b₀ (P.start σ)⟩

theorem Panel.focus_half
    (k : matchOn fs (P.start σ) ((P.focused q r b₀).start σ₁)) :
    matchOn fs (P.half σ) ((P.focused q r b₀).half σ₁) :=
  matchOn.half P.wheel q P.finite (r.support _ _) k f

theorem Panel.focus_value
    (k : matchOn fs (P.start σ) ((P.focused q r b₀).start σ₁))
    (m : P.onBit j a) (n : (P.focused q r b₀).onBit j₁ a) :
    σ j = σ₁ j₁ := by
  have p := (r.2 a).mp ((P.focused q r b₀).bit_inside n)
  have h := k _ p
  unfold Panel.onBit at m n
  simpa only [start,realize,m,n,BitFiber.read,focus_at p,change,Prod.mk.injEq,true_and,
    Bool.xor_right_inj] using h

end Xinghan.Joint
