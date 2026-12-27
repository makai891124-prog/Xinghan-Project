import ThirteenCoreMates

/-! 若同一条 AD 边的另一面也在控制分量内，各种外部分组都必须配到这一面。 -/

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

variable {k k' : Bool} {U W Z T : Face V}

def Panel.fixedMate (P : Panel G v x l f c) (j : K G v x l c)
    (fs : List (Face V)) (U : Face V) :=
  ∃ W, ∀ σ k, P.mates j fs σ k U W

def Panel.moves (P : Panel G v x l f c) (j : K G v x l c)
    (fs : List (Face V)) (U : Face V) :=
  P.edgePort j fs U ∧ ¬P.fixedMate j fs U

theorem Panel.edgePort.back_fixed (mini : Surgery.minimum (cut G v) x fs)
    (h : P.edgePort j fs U) (z₀ : P.onBit j z) (g : CyclicFace fs z U.2.2 U.2.1) :
    P.fixedMate j fs U := by
  have n : U.1 ≠ z := fun e => no_reverse mini (rim_clean P.wheel) h.2.2.2 (e.symm ▸ g)
  obtain ⟨r,_,s⟩ := read_cyclic mini.1 g
  exact ⟨(z,U.2.2,U.2.1),fun σ k =>
    ⟨h,⟨z₀,h.2.2.1,h.2.1,g⟩,
      z₀,n,(cut G v).symm s,r,region.self _ _ h.2.1,region.self _ _ h.2.2.1⟩⟩

theorem Panel.mates.lock (mini : Surgery.minimum (cut G v) x fs)
    (t : P.tightRows) (out : P.outBC j) (h : P.mates j fs σ k U W)
    (f : P.fixedMate j fs U) : ∀ τ k', P.mates j fs τ k' U W := by
  obtain ⟨Z,m⟩ := f
  obtain rfl := (m σ k).unique mini t out h
  exact m

theorem Panel.mates.pass (mini : Surgery.minimum (cut G v) x fs)
    (t : P.tightRows) (out : P.outBC j) (h : P.mates j fs σ k U W)
    (m : P.moves j fs U) : P.moves j fs W := by
  refine ⟨h.2.1,fun f => m.2 ⟨W,fun τ k' => ?_⟩⟩
  exact Panel.mates.swap mini.1 ((Panel.mates.swap mini.1 h).lock mini t out f τ k')

theorem Panel.moves.different (mini : Surgery.minimum (cut G v) x fs)
    (m : P.moves j fs U) (p : P.edgePort j fs W) (n : U ≠ W) :
    U.2 ≠ W.2 ∧ U.2 ≠ W.2.swap := by
  constructor
  · intro r
    apply n
    refine Prod.ext (one_third P.wheel mini m.1.2.2.2 ?_) r
    rw [r]
    exact p.2.2.2
  intro r
  apply m.2
  apply m.1.back_fixed mini p.1
  rw [r]
  exact p.2.2.2
end Xinghan.Joint
