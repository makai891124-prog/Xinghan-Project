import ThirteenSmallControlTen

/-! 两批十步环绕要求至少十二张接触面，排除表内至多三点的控制分量在六圈上的改配。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


theorem StarRun.small_fixed (run : StarRun P Q R j p₀ q₀)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (o : P.outBC j) (m : covered3 (fun i => Seen fs i ∧ P.onBit j i))
    (bnd : Hexagon.small (Interface.trace fs (P.onBit j)) ∨
      Hexagon.few (Interface.trace fs (P.onBit j))) : P.allFixed j fs := by
  intro U p
  apply Classical.byContradiction
  intro n
  have h : P.moves j fs U := ⟨p,n⟩
  have hi := h.at_most_ten mini fill t o m bnd
  have lo := run.at_least mini.1
  omega

def Panel.threeLocked (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (fs : List (Face V)) :=
  P.binaryBC Q R fs ∧ ∀ (j : K G v x l c) (b d : Bool), StarRun P Q R j b d →
    P.outBC j → covered3 (fun i => Seen fs i ∧ P.onBit j i) →
    Hexagon.small (Interface.trace fs (P.onBit j)) ∨
      Hexagon.few (Interface.trace fs (P.onBit j)) → P.allFixed j fs

theorem Panel.locked_of_binary (mini : Surgery.minimum (cut G v) x fs)
    (fill : TriangleSpan (cut G v).edge) (m : P.binaryBC Q R fs) : P.threeLocked Q R fs :=
  ⟨m,fun _ _ _ r => r.small_fixed mini fill m.1.1.1.1.1.1.1.1.2.1⟩

theorem Trio.three_locked (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) (fill : TriangleSpan (cut G v).edge) :
    ∃ ts, Surgery.minimum (cut G v) x ts ∧
      (P.threeLocked Q R ts ∨ Q.threeLocked R P ts ∨ R.threeLocked P Q ts) := by
  obtain ⟨ts,mini,e⟩ := h.three_binary bad surf fill
  refine ⟨ts,mini,?_⟩
  exact e.imp (Panel.locked_of_binary mini fill)
    (Or.imp (Panel.locked_of_binary mini fill) (Panel.locked_of_binary mini fill))

end Xinghan.Joint
