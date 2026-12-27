import ThirteenSupportSeen

/-! 四席边界使每一组的同层边界点都接得到同一个根。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}

def Panel.lane (P : Panel G v x l f c) (σ : Bits G v x l c) (k i : Bool) (a : V) :=
  P.axis σ k a = i

def laneRoot (k i : Bool) : Seat :=
  if i then (if k then q else s) else r

theorem Panel.join_rim (P : Panel G v x l f c) (m : Surface (cut G v).edge x fs)
    (σ : Bits G v x l c) (k i : Bool) (a : V)
    (hit : a = x p ∨ a = x q ∨ a = x r ∨ a = x s) (tag : P.lane σ k i a) :
    Walk (Support.support (joinedGraph G v x) (cap x fs)).edge
      (P.lane σ k i) (x (laneRoot k i)) a := by
  let H := Support.support (joinedGraph G v x) (cap x fs)
  have pq : H.edge (x p) (x q) := P.aux_edge m (by simp [rim4])
  have qr : H.edge (x q) (x r) := P.aux_edge m (by simp [rim4])
  have rs : H.edge (x r) (x s) := P.aux_edge m (by simp [rim4])
  have sp : H.edge (x s) (x p) := P.aux_edge m (by simp [rim4])
  have h := Twin.chart_of_same P.chart (valid (pin := lanePin x l) P.proper σ).2.1
  have a₀ (k) := P.axis_outer σ k false (a := x p) (h.read p)
  have r₁ (k) := P.axis_outer σ k false (a := x r) (h.read r)
  have q₀ := P.axis_inner σ false false (a := x q) (h.read q)
  have q₁ := P.axis_inner σ true true (a := x q) (h.read q)
  have s₀ := P.axis_inner σ false true (a := x s) (h.read s)
  have s₁ := P.axis_inner σ true false (a := x s) (h.read s)
  have := a₀ false
  have := a₀ true
  have := r₁ false
  have := r₁ true
  unfold lane at tag ⊢
  cases k <;> cases i <;> rcases hit with rfl|rfl|rfl|rfl
  all_goals first | exact .start tag | skip
  · exact .step (.step (.start (r₁ false)) (.inr qr) q₀) (.inr pq) tag
  · exact .step (.start (r₁ false)) (.inr qr) tag
  · grind only
  · grind only
  · grind only
  · grind only
  · exact .step (.step (.start (r₁ true)) (.inl rs) s₁) (.inl sp) tag
  · grind only
  · exact .step (.start (r₁ true)) (.inl rs) tag
  · grind only
  · grind only
  grind only
end Xinghan.Joint
