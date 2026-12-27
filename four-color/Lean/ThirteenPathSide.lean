import ThirteenPathNear

/-! 分隔分量的每个点和内侧第三点与控制位在同一侧。 -/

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

variable {k : K G v x l c} {y : Joined V} {ts : List (Joined V)}

variable {m : K G v x l c'} {β γ : Bool}

variable (run : AdRun P Q j p₀ q₀)

include run

theorem AdRun.wall_side (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (on : P.onBit k a) : p₀ = q₀ ↔ P.rSide a := by
  obtain ⟨y,h⟩ := run.some_bridge surf
  have hs := (P.bridge_common wall.2.1 wall.1 surf h.1).1
  have hj := h.1.2.2.2.1
  have g := P.frame_link (edges_of_cyclic surf h.1.1).2.2
  have e : P.rSide y.left ↔ P.rSide y.src :=
    g.2.2 (.inl (run.relation _ hj).1) (.inr (wall.2.2 _ hs))
  have t := P.pass_reach (.inr (P.frame_free.mpr (.inr (wall.2.2 _ hs)))) (P.on_path hs on)
  exact ((run.relation _ hj).2.trans e).trans (P.region_same t)

theorem AdRun.inner_side (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (h : P.innerFace Q j k fs a b d) : p₀ = q₀ ↔ P.rSide d := by
  have t := h.2.1
  have ad := run.inward_ad h.2.2.2.1
  exact (run.wall_side wall surf t).trans
    ((P.frame_link (inner_edges surf h.1).2.1).2.2 (.inr (wall.2.2 _ t)) (.inl ad))

theorem AdRun.outer_j (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (h : P.innerFace Q j k fs a b d) (ne : p₀ ≠ q₀) : P.onBit j d :=
  (h.2.2.2.1.resolve_right (fun s => ne ((run.inner_side wall surf h).mpr s.2))).1

theorem AdRun.inner_pin (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (h : P.innerFace Q j k fs a b d) (eq : p₀ = q₀) : (P.frame d).root := by
  have s := (run.inner_side wall surf h).mp eq
  exact ⟨s,(h.2.2.2.1.resolve_left (fun z => z.2 s)).1⟩
end Xinghan.Joint
