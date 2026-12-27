import ThirteenObservedChoice

/-! 三块反设在表内仍是三块。原有的有向面表一旦给定，三角形生成闭走与邻点连接都由定理提供。 -/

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


theorem Trio.disc_projection (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (q : Surgery.minimum (cut G v) x fs) (r : roster fs s₁) (b₀ : V → Color) :
    let L := P.focused q r b₀
    let M := Q.focused q r b₀
    let N := R.focused q r b₀
    Trio L M N ∧ (L.discBC M N fs ∨ M.discBC N L fs ∨ N.discBC L M fs) := by
  have k := h.focused bad q r b₀
  exact ⟨k,k.disc_choices (P.focus_bad q bad) (reduced_min P.wheel q)
    (disc_span P.wheel q) (reduced_links P.wheel q)⟩

theorem Trio.critical_disc (h : Trio P Q R)
    (crit : Reduction.Critical G s₁) (q : Surgery.minimum (cut G v) x fs) :
    P.discBC Q R fs ∨ Q.discBC R P fs ∨ R.discBC P Q fs :=
  h.disc_choices (crit.no_double P.wheel.rim (by simp)) q
    (critical_span P.wheel q crit) (critical_links P.wheel q crit)

theorem Trio.critical_surface (h : Trio P Q R)
    (crit : Reduction.Critical G s₁) (m : Surface (cut G v).edge x fs) :
    ∃ ts, Surgery.minimum (cut G v) x ts ∧
      (P.discBC Q R ts ∨ Q.discBC R P ts ∨ R.discBC P Q ts) := by
  obtain ⟨ts,u⟩ := minimize m
  exact ⟨ts,u,h.critical_disc crit u⟩

end Xinghan.Joint
