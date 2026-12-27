import ThirteenBoundaryBanks

/-! 固定一行与一个控制点，允许只翻本位再选择所需的 B 或 C。 -/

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

open Xinghan.Joint.Shore Pulse

theorem Panel.retarget (P : Panel G v x l f c) (out : P.outBC j)
    (on : P.onBit j u) (σ : Bits G v x l c) (k i : Bool) :
    ∃ τ, P.start τ u = f (innerInk k i) ∧ ∀ a, ¬P.onBit j a → P.start τ a = P.start σ a := by
  have pick : ∀ z, z = B ∨ z = C →
      ∃ τ, P.start τ u = f z ∧ ∀ a, ¬P.onBit j a → P.start τ a = P.start σ a := by
    intro z m
    by_cases g : P.start σ u = f z
    · exact ⟨σ,g,fun _ _ => rfl⟩
    have n := (P.flip_at_tag σ j u).mpr on
    have bc := P.bc_two (P.frame_bc.mp (out _ on).1)
    have p := bc σ
    have q := bc (toggleAt j σ)
    exact ⟨toggleAt j σ,by grind only,fun a r => Classical.byContradiction fun e =>
      r ((P.flip_at_tag σ j a).mp (Ne.symm e))⟩
  apply pick
  cases k <;> cases i <;> simp [innerInk]

theorem Panel.not_inside (P : Panel G v x l f c)
    (out : P.outBC j) (on : P.onBit j u) (ua : (cut G v).edge u a)
    (off : ¬P.onBit j a) (σ : Bits G v x l c) (k : Bool) :
    P.start σ a = f (outerInk (P.axis σ k a)) := by
  have ad := ((P.adjacent_row out on ua).resolve_left off).1
  have p := P.ad_two (P.frame_ad.mp ad) σ
  rcases p with m|m
  · rw [P.axis_outer σ k false m]; exact m
  rw [P.axis_outer σ k true m]; exact m

theorem Panel.layer_shift (P : Panel G v x l f c) (k i : Bool) :
    (f (innerInk k i)).1 ≠ (f (outerInk i)).1 := by
  have h := has_palette P.chart P.pair
  cases k <;> cases i <;> simp only [innerInk,outerInk,h.rest,h.hit] <;>
    exact fun g => h.apart (h.rest.trans (g.symm.trans h.hit.symm))

end Xinghan.Joint
