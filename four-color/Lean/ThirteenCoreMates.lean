import ThirteenCoreFaces

/-! 有向三角面按控制点在首位来书写。配对自动交换余下两端的次序。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core

variable {k : Bool} {U W Z : Face V}

def Panel.edgePort (P : Panel G v x l f c) (j : K G v x l c)
    (fs : List (Face V)) (U : Face V) :=
  P.onBit j U.1 ∧ ¬P.onBit j U.2.1 ∧ ¬P.onBit j U.2.2 ∧ CyclicFace fs U.1 U.2.1 U.2.2

def Panel.mates (P : Panel G v x l f c) (j : K G v x l c) (fs : List (Face V))
    (σ : Bits G v x l c) (k : Bool) (U W : Face V) :=
  P.edgePort j fs U ∧ P.edgePort j fs W ∧
    P.counter j σ k U.1 U.2.1 U.2.2 W.1 W.2.2 W.2.1

theorem Panel.mates.diff (h : P.mates j fs σ k U W) : U ≠ W :=
  fun e => h.2.2.2.1 (congrArg Prod.fst e)

theorem Panel.mates.swap (q : Surface (cut G v).edge x fs) (h : P.mates j fs σ k U W) :
    P.mates j fs σ k W U := by
  obtain ⟨a,_,b⟩ := read_cyclic q h.1.2.2.2
  obtain ⟨_,n,_,_,m,f⟩ := h.2.2
  exact ⟨h.2.1,h.1,h.1.1,n.symm,(cut G v).symm b,a,region.symm f,region.symm m⟩

theorem Panel.edgePort.has_mate (mini : Surgery.minimum (cut G v) x fs)
    (t : P.tightRows) (out : P.outBC j) (p : P.edgePort j fs U)
    (σ : Bits G v x l c) (k : Bool) : ∃ W, P.mates j fs σ k U W := by
  obtain ⟨z,d,e,i,m,_⟩ := P.face_pair mini t out p.1 p.2.1 p.2.2.1 p.2.2.2 σ k
  exact ⟨(z,e,d),p,⟨i.1,i.2.2.2.2.2.ends.1,i.2.2.2.2.1.ends.1,m⟩,i⟩

theorem Panel.mates.unique (mini : Surgery.minimum (cut G v) x fs)
    (t : P.tightRows) (out : P.outBC j)
    (m : P.mates j fs σ k U W) (n : P.mates j fs σ k U Z) : W = Z := by
  have i := m.1
  obtain ⟨a,b,c⟩ := P.active_triple mini t out i.1 i.2.1 i.2.2.1
    ((read_nonzero P.wheel mini).mp (.inl i.2.2.2)) m.2.2
    ((read_nonzero P.wheel mini).mp (.inr m.2.1.2.2.2)) n.2.2
    ((read_nonzero P.wheel mini).mp (.inr n.2.1.2.2.2))
  exact Prod.ext a (Prod.ext c b)
end Xinghan.Joint
