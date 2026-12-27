import ThirteenSmallControlCancel

/-! 六圈上的两种内路和一条可实现外路，给出十张接触面的上界。 -/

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


theorem Panel.binaryRing.clean (h : P.binaryRing j fs a b d e z u)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (o : P.outBC j) (m : covered3 (fun i => Seen fs i ∧ P.onBit j i))
    (six : ∀ σ, P.activeSix j fs σ)
    (small : Hexagon.small (Interface.trace fs (P.onBit j))) : P.noCancel j fs := by
  obtain ⟨σ,k,p⟩ := h.2.2.1
  obtain ⟨i,r⟩ := h.paths mini fill t o six small σ
  have col : P.start σ a = f (outerInk i) := by
    have q := (Reduction.reverse_walk (r false).1).ends
    exact q.1.2.resolve_left fun g =>
      (Panel.current.near mini o (Int.ne_of_gt h.1.2.1)).2.1.1.ad o
        (P.frame_bc.mp (by cases i; exact .inl ⟨σ,g⟩; exact .inr ⟨σ,g⟩))
  have h₀ := P.inside_both (b := z) (M := Seen fs) o col (fun k => (r k).1)
  have na := (Panel.current.near mini o (Int.ne_of_gt h.1.2.1)).2.1.1
  have nd := (Panel.current.near mini o (Int.ne_of_gt h.1.2.2.1)).2.2.1
  have ad := Hexagon.not_reverse h.1.2.1 h.1.2.2.1
  obtain ⟨w,on,_,_,r⟩ := Panel.current.face mini h.1.2.2.1
  exact h₀.survive mini fill t o m ad na nd
    ⟨w,⟨_,_,r⟩,on,(cut G v).symm (read_cyclic mini.1 r).2.2⟩ p

theorem Panel.moves.at_most_ten (h : P.moves j fs U)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (o : P.outBC j) (m : covered3 (fun i => Seen fs i ∧ P.onBit j i))
    (bnd : Hexagon.small (Interface.trace fs (P.onBit j)) ∨
      Hexagon.few (Interface.trace fs (P.onBit j))) :
    (P.star j fs).length ≤ 10 := by
  have b := bnd.elim id (Hexagon.few.small_bound (P.trace_balanced _ mini.1))
  have six := fun σ => (h.active_three mini fill t o σ).six mini o
  obtain ⟨a,l,d,e,z,u,g⟩ := h.binary mini fill t o b
  have clean := g.clean mini fill t o m six b
  have q := (six (fun _ => false)).net false mini o b
  have nd := trace_once (P.onBit j) (sides_once P.wheel mini)
  have sub : Interface.trace fs (P.onBit j) ⊆ Hexagon.order a l d e z u := by
    rintro ⟨x,y⟩ n
    exact (g.1.table q x y).mp (forward_pos n (clean _ _ n))
  have w : (Interface.trace fs (P.onBit j)).length ≤ 6 := nd.length_le_of_subset sub
  have := P.star_four_extra o mini m
  omega

end Xinghan.Joint
