import ThirteenSplitBarrier

/-! 两类路段换手时，实际的交点仍在有非零余边的集合内。 -/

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


def Panel.bloc (P : Panel G v x l f c) (j : K G v x l c) (fs : List (Face V))
    (τ : Bits G v x l c) (i : Bool) (a : V) :=
  P.liveGate j fs a ∧ P.start τ a = f (outerInk i)

theorem Panel.meet_bloc (P : Panel G v x l f c) (mini : Surgery.minimum (cut G v) x fs)
    (t : P.tightRows) (o : P.outBC j)
    (p : Bridge.meeting (joinedGraph G v x) (Seen fs) (P.onBit j)
      (P.start τ) (f (innerInk k r₀)) (f (outerInk r₀)) z) :
    P.bloc j fs τ r₀ z := by
  obtain ⟨m,q,⟨u,l₀,_,on,e⟩,w,w₀,col,off,l⟩ := p
  have n : P.nearJ j z := ⟨P.off_outer o q,u,on,P.on_real on e⟩
  have ne : mask c z ≠ mask c u := by
    rw [P.frame_bc.mp (o _ on).1]
    exact n.ad o
  have h : P.tableGate j fs z :=
    ⟨n.1,⟨u,on,P.cross_on_table t mini m l₀ (P.on_real on e) ne⟩,
      P.table_outer mini t o n m w₀ off col l⟩
  exact ⟨h.active mini t o,q⟩

theorem Panel.bloc.extend (p : P.bloc j fs τ r₀ a) (q : P.bloc j fs τ r₀ b)
    (mini : Surgery.minimum (cut G v) x fs) (t : P.tightRows) (o : P.outBC j)
    (k : Bool) (g : M a)
    (inside : ∀ x y, P.bloc j fs τ r₀ x → P.bloc j fs τ r₀ y → M x →
      P.innerWay j (Seen fs) τ k r₀ x y → M y)
    (outside : ∀ x y, P.bloc j fs τ r₀ x → P.bloc j fs τ r₀ y → M x →
      P.bank j τ k x y → M y) : M b := by
  let L := f (innerInk k r₀)
  let R := f (outerInk r₀)
  have path := P.port_path t mini p.1.seen q.1.seen k p.2 q.2
  have cover := Bridge.band.covered (P.joined_forest t τ).2.2.1 (Seen fs) (P.onBit j) L R
  have ne : L ≠ R := fun h => P.layer_shift k r₀ (congrArg Prod.fst h)
  apply Split.invariant path p q g cover
  · exact fun _ c u v => P.meet_bloc mini t o (Bridge.half.both ne c u v)
  rintro x y u v h (m|m)
  · exact inside _ _ u v h m
  apply outside _ _ u v h
  apply P.bank_of_two u.2
  exact Fixed.stay_inside m fun _ w =>
    ⟨w.ends.2.elim And.right (fun r => P.off_outer o r.1),w.ends.1.2⟩

end Xinghan.Joint
