import ThirteenSplitPermanent

/-! 同色端点在一套分组中若全部彼此分开，在所有行中都将彼此分开。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible Hexagon Split

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


theorem Panel.bloc.isolated (p : P.bloc j fs σ r₀ a) (q : P.bloc j fs σ r₀ b)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (o : P.outBC j)
    (iso : ∀ x y, P.bloc j fs σ r₀ x → P.bloc j fs σ r₀ y → P.bank j σ k x y → x = y)
    (ne : a ≠ b) : P.barred j a b := by
  let M := fun z => a = z ∨ P.innerWay j (Seen fs) σ k r₀ a z
  have h : M b := by
    apply p.extend q mini t o k (M := M) (.inl rfl)
    · rintro x y u v (rfl|m) w
      · exact .inr w
      exact .inr (Walk.append m w)
    intro x y u v g f
    exact iso _ _ u v f ▸ g
  exact (h.resolve_left ne).barrier fill t o ne (p.1.gate mini o).1 p.2

theorem Panel.bloc.any_pair (p : P.bloc j fs σ r₀ a) (q : P.bloc j fs σ r₀ b)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (o : P.outBC j) (ne : a ≠ b) (g : ¬P.barred j a b) (k : Bool) :
    ∃ x y, P.bloc j fs σ r₀ x ∧ P.bloc j fs σ r₀ y ∧ x ≠ y ∧ P.bank j σ k x y := by
  apply Classical.byContradiction
  intro no
  exact g (p.isolated (k := k) q mini fill t o (fun _ _ s r m =>
    Classical.byContradiction fun n => no ⟨_,_,s,r,n,m⟩) ne)

end Xinghan.Joint
