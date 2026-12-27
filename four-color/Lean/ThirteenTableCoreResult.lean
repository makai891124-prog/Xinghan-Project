import ThirteenTableCoreRoster

/-! 接回三块分支。最小反例中十四面下界不再另需邻点连接假设，且两种视图逐点共用十时刻记录。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore LiftWalk TableCore

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


theorem StarRun.critical_fourteen (run : StarRun P Q R j p₀ q₀) {s : List V}
    (crit : Reduction.Critical G s) (mini : Surgery.minimum (cut G v) x fs)
    (all : P.allCross) (lost : P.bothLost) :
    14 ≤ (P.star j fs).length :=
  run.fourteen all lost mini.1 (critical_links P.wheel mini crit)

theorem Trio.critical_fans (h : Trio P Q R) {s : List V}
    (crit : Reduction.Critical G s) (bad : ¬DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) :
    ∃ ts, Surgery.minimum (cut G v) x ts ∧
      (P.fourteenFork Q R ts ∨ Q.fourteenFork R P ts ∨ R.fourteenFork P Q ts) := by
  obtain ⟨ts,mini⟩ := minimize surf
  exact ⟨ts,mini,h.three_fourteen bad mini.1 (critical_links P.wheel mini crit)⟩

theorem Panel.history_reduced (P : Panel G v x l f c)
    (mini : Surgery.minimum (cut G v) x fs) {s : List V} (r : roster fs s)
    (h : matchOn fs (P.start σ) c') (m : Seen fs a) :
    P.history σ a = tenAt (reduced G v fs) v x f s c' 0 a :=
  matchOn.ten P.wheel mini P.finite (r.support G v) h f 0 m

end Xinghan.Joint
