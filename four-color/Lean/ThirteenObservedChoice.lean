import ThirteenObservedTrio

/-! 在指定的同一张最短表上合并三块分支的时间与空间约束，不再另选一张表。 -/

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


theorem Panel.lock_all (mini : Surgery.minimum (cut G v) x fs)
    (fill : TriangleSpan (cut G v).edge) (t : P.extendedBC Q R fs) :
    P.threeLocked Q R fs := by
  have a := Panel.routed mini (Panel.pair_all t mini)
  have b := Panel.global_of_sync mini fill (Panel.make_sync mini a)
  have d := Panel.active_of_visible mini fill (Panel.visible_of_global mini b)
  have e := Panel.binary_of_ring mini fill (Panel.ring_of_active mini fill d)
  exact Panel.locked_of_binary mini fill e

def Panel.discBC (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (fs : List (Face V)) :=
  P.threeLocked Q R fs ∧
    ∀ j b d, StarRun P Q R j b d → 14 ≤ (P.star j fs).length

theorem Trio.disc_ready (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (mini : Surgery.minimum (cut G v) x fs)
    (fill : TriangleSpan (cut G v).edge) (g : ConnectedLinks (cut G v).edge fs)
    (t : P.extendedBC Q R fs) : P.discBC Q R fs :=
  ⟨Panel.lock_all mini fill t, fun _ _ _ run =>
    run.fourteen (h.allCross bad (surface_rim mini.1) t.1.1) t.2.2.1 mini.1 g⟩

theorem Trio.disc_choices (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (mini : Surgery.minimum (cut G v) x fs)
    (fill : TriangleSpan (cut G v).edge) (g : ConnectedLinks (cut G v).edge fs) :
    P.discBC Q R fs ∨ Q.discBC R P fs ∨ R.discBC P Q fs :=
  (h.three_extended bad mini.1 fill).imp (h.disc_ready bad mini fill g)
    (Or.imp (h.rot.disc_ready bad mini fill g) (h.rot.rot.disc_ready bad mini fill g))

end Xinghan.Joint
