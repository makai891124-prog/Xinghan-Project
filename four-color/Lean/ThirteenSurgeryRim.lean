import ThirteenSurgeryKept

/-! 外侧 BC 控制点的任一外邻面都避开 q、r、s 三席。其余两席不在面上时分别接回 q、s。 -/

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

open Xinghan.Joint.Shore Pulse Surgery

theorem Panel.avoid_middle (P : Panel G v x l f c) (out : P.outBC j)
    (on : P.onBit j u) (ua : (cut G v).edge u a) :
    a ≠ x q ∧ a ≠ x r ∧ a ≠ x s := by
  let σ : Bits G v x l c := fun _ => false
  have ch := Twin.chart_of_same P.chart (valid (pin := lanePin x l) P.proper σ).2.1
  have t := P.adjacent_row out on ua
  refine ⟨?_,?_,?_⟩
  · intro z₀
    subst a
    have h := t.resolve_left (P.control_off j q)
    exact (P.frame_good _).mp h.1 (.inl ⟨σ,ch.read q⟩)
  · intro z₀
    subst a
    have h := t.resolve_left (P.control_off j r)
    exact h.2 (.start (.inl (P.frame_ad.mp (.inl ⟨σ,ch.read r⟩))))
  intro z₀
  subst a
  have h := t.resolve_left (P.control_off j s)
  exact (P.frame_good _).mp h.1 (.inr ⟨σ,ch.read s⟩)

theorem rim_side (wheel : Fixed.Wheel G v x) {T : V → Prop}
    (q₀ : ¬T (x q)) (r₀ : ¬T (x r)) (s₀ : ¬T (x s)) :
    ∀ i, Surgery.side (cut G v) T (x r) (x i) := by
  have l₀ : Walk (cut G v).edge (fun i => ¬ T i) (x r) (x q) :=
    .step (.start r₀) (.inr (wheel.edge q)) q₀
  have m₀ : Walk (cut G v).edge (fun i => ¬ T i) (x r) (x s) :=
    .step (.start r₀) (.inl (wheel.edge r)) s₀
  intro i
  cases i
  · by_cases h : T (x p)
    · exact .inl h
    exact .inr (l₀.step (.inr (wheel.edge p)) h)
  · exact .inr l₀
  · exact .inr (.start r₀)
  · exact .inr m₀
  by_cases h : T (x t)
  · exact .inl h
  exact .inr (m₀.step (.inl (wheel.edge s)) h)

end Xinghan.Joint
