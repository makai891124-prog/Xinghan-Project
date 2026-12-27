import ThirteenInterfaceEnd

/-! 允许所有外邻点同时交换 A 与 D。只比较两点是否同色。 -/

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

def Panel.sameClasses (P : Panel G v x l f c) (j : K G v x l c)
    (σ τ : Bits G v x l c) :=
  ∀ a b, P.nearJ j a → P.nearJ j b →
    (P.start σ a = P.start σ b ↔ P.start τ a = P.start τ b)

theorem Panel.nearJ.ad (m : P.nearJ j a) (out : P.outBC j) : mask c a ≠ (f B).1 := by
  obtain ⟨h,z,q,e⟩ := m
  exact P.frame_ad.mp ((P.adjacent_row out q ((cut G v).symm e)).resolve_left h).1

theorem Panel.exchange_classes (P : Panel G v x l f c) (out : P.outBC j)
    (opp : ∀ a, P.nearJ j a → P.start σ a ≠ P.start τ a) :
    P.sameClasses j σ τ := by
  intro a b p q
  have := opp _ p
  have := opp _ q
  have := P.ad_two (p.ad out) σ
  have := P.ad_two (p.ad out) τ
  have := P.ad_two (q.ad out) σ
  have := P.ad_two (q.ad out) τ
  grind only

theorem Panel.match_inner (P : Panel G v x l f c) (out : P.outBC j)
    (σ τ : Bits G v x l c) (k k' i r₀ : Bool) :
    ∃ ρ, (∀ z, ¬P.onBit j z → P.start ρ z = P.start σ z) ∧
      ∀ z, P.start τ z = f (innerInk k' r₀) → P.onBit j z → P.start ρ z = f (innerInk k i) := by
  have ex : ∃ y, innerInk y i = innerInk k' r₀ := by
    by_cases h : i = r₀
    · exact ⟨k',by rw [h]⟩
    exact ⟨!k',by cases k' <;> cases i <;> cases r₀ <;> simp_all [innerInk]⟩
  obtain ⟨y,e⟩ := ex
  rw [←e]
  exact P.choose_control out σ τ k y i
end Xinghan.Joint
