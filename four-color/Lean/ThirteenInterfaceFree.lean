import ThirteenInterfaceReverse

/-! 若所有外邻点所属 AD 分量都能翻动，交换同色类就能处理另一种方向。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}

theorem Panel.ad_alt (P : Panel G v x l f c) {ρ : Bits G v x l c}
    (ad : mask c a ≠ (f B).1)
    (m : P.start σ a ≠ P.start τ a) (n : P.start σ a ≠ P.start ρ a) :
    P.start τ a = P.start ρ a := by
  have := P.ad_two ad σ
  have := P.ad_two ad τ
  have := P.ad_two ad ρ
  grind only

theorem Panel.jump.free (h : P.jump j σ τ k k' a b) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (out : P.outBC j) (free : P.allFreeNear j)
    (neq : P.start σ a ≠ P.start τ a) : ¬P.narrowGates j σ := by
  have e := P.ad_alt (h.1.ad out) (P.reversed σ (h.1.ad out) (free a h.1)) neq
  have m : P.jump j σ (P.copyNear j (P.reverseAD σ) τ) k k' a b :=
    ⟨h.1,h.2.1,h.2.2.1,fun g => h.2.2.2 ((P.copy_bank fill h.1 e).mp g)⟩
  exact m.class_wide t out (P.reverse_classes out free σ τ)

theorem Panel.pin_reaches_seat (P : Panel G v x l f c) (m : a ∈ l)
    (pin : tag (cut G v).edge (lanePin x l) c a = none) :
    ∃ i, Reach (cut G v).edge c a (x i) := by
  have n : ¬ Free (cut G v).edge (lanePin x l) c a := by
    intro h
    simp [tag,h] at pin
  unfold Free at n
  obtain ⟨d,h⟩ := not_forall.mp n
  obtain ⟨path,p⟩ := Classical.not_imp.mp h
  have mem : d ∈ l := by
    induction path with
    | start => exact m
    | step _ e _ _ =>
      exact e.elim (fun a => (P.finite.2 _ _ a.1).2) (fun a => (P.finite.2 _ _ a.1).1)
  obtain ⟨i,rfl⟩ := (not_not.mp p).resolve_left (not_not.mpr mem)
  exact ⟨i,path⟩
end Xinghan.Joint
