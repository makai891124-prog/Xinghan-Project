import ThirteenSplitBloc

/-! 切分一批同色端点时，分界必有一条本层外路，或有一对在任何行都无法外接的点。 -/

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


theorem Panel.bloc.cross (p : P.bloc j fs τ r₀ a) (q : P.bloc j fs τ r₀ b)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (o : P.outBC j) (k : Bool) (g : M a) (n : ¬M b) :
    ∃ x y, P.bloc j fs τ r₀ x ∧ P.bloc j fs τ r₀ y ∧ M x ∧ ¬M y ∧
      ((P.innerWay j (Seen fs) τ k r₀ x y ∧ P.barred j x y) ∨ P.bank j τ k x y) := by
  apply Classical.byContradiction
  intro no
  apply n
  apply p.extend q mini t o k g
  · intro x y u v h w
    apply Classical.byContradiction
    intro l
    have ne : x ≠ y := fun e => l (e ▸ h)
    exact no ⟨x,y,u,v,h,l,.inl ⟨w,w.barrier fill t o ne (u.1.gate mini o).1 u.2⟩⟩
  intro x y u v h w
  exact Classical.byContradiction fun m => no ⟨x,y,u,v,h,m,.inr w⟩

theorem Panel.bloc.separated (p : P.bloc j fs τ r₀ a) (q : P.bloc j fs τ r₀ b)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (o : P.outBC j) (n : ¬P.bank j τ k a b) :
    ∃ x y, P.bloc j fs τ r₀ x ∧ P.bloc j fs τ r₀ y ∧ P.bank j τ k a x ∧
      ¬P.bank j τ k a y ∧ P.innerWay j (Seen fs) τ k r₀ x y ∧ P.barred j x y := by
  have g : P.bank j τ k a a := region.self _ _ (p.1.gate mini o).1.1
  obtain ⟨x,y,u,v,h,l,r⟩ := p.cross (M := P.bank j τ k a) q mini fill t o k g n
  exact ⟨x,y,u,v,h,l,r.resolve_right (fun e => l (region.trans h e))⟩

end Xinghan.Joint
