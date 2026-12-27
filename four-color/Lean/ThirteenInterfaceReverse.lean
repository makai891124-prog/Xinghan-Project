import ThirteenInterfaceClassJump

/-! 仅翻动自由 AD 分量，BC 点逐个不动。 -/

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

def Panel.freeOuter (P : Panel G v x l f c) (i : K G v x l c) :=
  ∃ z, P.onBit i z ∧ mask c z ≠ (f B).1

noncomputable def Panel.reverseAD (P : Panel G v x l f c) (σ : Bits G v x l c) :
    Bits G v x l c :=
  fun i => if P.freeOuter i then !(σ i) else σ i

theorem Panel.reversed (P : Panel G v x l f c) (σ : Bits G v x l c)
    (ad : mask c a ≠ (f B).1) (free : tag (cut G v).edge (lanePin x l) c a ≠ none) :
    P.start σ a ≠ P.start (P.reverseAD σ) a := by
  cases h : tag (cut G v).edge (lanePin x l) c a with
  | none => exact (free h).elim
  | some i =>
    have g : P.freeOuter i := ⟨a,h,ad⟩
    exact mt (P.at_tag h _ _).mp (by simp [reverseAD,g])

theorem Panel.reverse_bc (P : Panel G v x l f c) (σ : Bits G v x l c)
    (bc : mask c a = (f B).1) : P.start (P.reverseAD σ) a = P.start σ a := by
  cases h : tag (cut G v).edge (lanePin x l) c a with
  | none => simp [start,realize,h,BitFiber.read]
  | some i =>
    have n : ¬P.freeOuter i := by
      rintro ⟨z,m,g⟩
      exact g ((mask_along (P.on_path m h)).trans bc)
    exact (P.at_tag h _ _).mpr (by simp [reverseAD,n])

def Panel.allFreeNear (P : Panel G v x l f c) (j : K G v x l c) :=
  ∀ a, P.nearJ j a → tag (cut G v).edge (lanePin x l) c a ≠ none

theorem Panel.reverse_classes (P : Panel G v x l f c) (out : P.outBC j)
    (free : P.allFreeNear j) (σ τ : Bits G v x l c) :
    P.sameClasses j σ (P.copyNear j (P.reverseAD σ) τ) := by
  apply P.exchange_classes out
  intro a n
  rw [←n.agree (P.copy_agrees j (P.reverseAD σ) τ)]
  exact P.reversed σ (n.ad out) (free a n)
end Xinghan.Joint
