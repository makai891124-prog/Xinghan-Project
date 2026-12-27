import ThirteenCoreThree

/-! 把最短表上逐面配对与不同分组间的改配下界接回三块反设。 -/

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

def Panel.routes (P : Panel G v x l f c) (j : K G v x l c)
    (fs : List (Face V)) :=
  ∀ U, P.edgePort j fs U →
    (∀ σ k, ∃ W, P.mates j fs σ k U W ∧ ∀ Z, P.mates j fs σ k U Z → W = Z) ∧
    (P.fixedMate j fs U ∨
      ∃ s : List (Face V), 3 ≤ s.length ∧ s.Nodup ∧
        (∀ i ∈ s, P.moves j fs i ∧ P.acrossBC j fs i) ∧
        (∀ i ∈ s, ∀ r ∈ s, i ≠ r → i.2 ≠ r.2 ∧ i.2 ≠ r.2.swap))

theorem Panel.all_routes (P : Panel G v x l f c)
    (mini : Surgery.minimum (cut G v) x fs) (t : P.tightRows) (out : P.outBC j) :
    P.routes j fs := by
  intro U m
  constructor
  · intro σ k
    obtain ⟨W,h⟩ := m.has_mate mini t out σ k
    exact ⟨W,h,fun _ => h.unique mini t out⟩
  exact or_iff_not_imp_left.mpr fun n =>
    Panel.moves.three_across mini t out ⟨m,n⟩

def Panel.routedBC (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (fs : List (Face V)) :=
  P.pairedBC Q R fs ∧ ∀ j, P.outBC j → P.routes j fs

theorem Panel.routed (mini : Surgery.minimum (cut G v) x fs) (a : P.pairedBC Q R fs) :
    P.routedBC Q R fs :=
  ⟨a,fun _ => P.all_routes mini a.1.2.1⟩

theorem Trio.three_routed (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) (fill : TriangleSpan (cut G v).edge) :
    ∃ ts, Surgery.minimum (cut G v) x ts ∧
      (P.routedBC Q R ts ∨ Q.routedBC R P ts ∨ R.routedBC P Q ts) := by
  obtain ⟨ts,mini,e⟩ := h.three_paired bad surf fill
  refine ⟨ts,mini,?_⟩
  exact e.imp (Panel.routed mini) (Or.imp (Panel.routed mini) (Panel.routed mini))
end Xinghan.Joint
