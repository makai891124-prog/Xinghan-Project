import ThirteenBridgeChange

/-! 同色的内外交接点至多两个时，两个分组必须选中同一张实际三角面。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}

theorem Panel.mates.uniform (mini : Surgery.minimum (cut G v) x fs)
    (t : P.tightRows) (out : P.outBC j) (small : P.narrowGates j σ)
    (agree : P.agreeNear j σ τ)
    (g : P.mates j fs σ k U W) (h : P.mates j fs τ k' U Z) : W = Z := by
  apply Classical.byContradiction
  intro n
  rcases g.change mini t out h n with r|r
  · exact r.wide t out agree small
  exact r.wide t out agree small

theorem Panel.mates.stays (mini : Surgery.minimum (cut G v) x fs)
    (t : P.tightRows) (out : P.outBC j) (small : P.narrowGates j σ)
    (g : P.mates j fs σ k U W) (agree : P.agreeNear j σ τ) (k' : Bool) :
    P.mates j fs τ k' U W := by
  obtain ⟨Z,h⟩ := g.1.has_mate mini t out τ k'
  exact (g.uniform mini t out small agree h).symm ▸ h

theorem Panel.agree_refl (P : Panel G v x l f c) (j : K G v x l c)
    (σ : Bits G v x l c) : P.agreeNear j σ σ := fun _ _ _ => rfl

theorem Panel.agree_flip (P : Panel G v x l f c) (j : K G v x l c)
    (σ : Bits G v x l c) : P.agreeNear j σ (toggleAt j σ) :=
  fun a h _ => Classical.byContradiction fun n => h ((P.flip_at_tag σ j a).mp n)

theorem Panel.mates.four_layers (mini : Surgery.minimum (cut G v) x fs)
    (t : P.tightRows) (out : P.outBC j) (small : P.narrowGates j σ)
    (g : P.mates j fs σ k U W) :
    ∀ r, P.mates j fs σ r U W ∧ P.mates j fs (toggleAt j σ) r U W :=
  fun r => ⟨g.stays mini t out small (P.agree_refl j σ) r,
    g.stays mini t out small (P.agree_flip j σ) r⟩

theorem Panel.mates.frozen (mini : Surgery.minimum (cut G v) x fs)
    (t : P.tightRows) (out : P.outBC j) (small : P.narrowGates j σ)
    (fixed : ∀ τ, P.agreeNear j σ τ)
    (g : P.mates j fs σ k U W) : P.fixedMate j fs U :=
  ⟨W,fun τ => g.stays mini t out small (fixed τ)⟩
end Xinghan.Joint
