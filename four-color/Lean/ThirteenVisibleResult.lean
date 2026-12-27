import ThirteenVisibleEdges

/-! 至多五个余边端点足以固定所有行的配对。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


theorem Panel.active_or_fixed (P : Panel G v x l f c)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (out : P.outBC j) :
    P.allFixed j fs ∨ ∀ σ, P.activeSix j fs σ := by
  by_cases m : P.allFixed j fs
  · exact .inl m
  unfold allFixed at m
  obtain ⟨U,n⟩ := not_forall.mp m
  have h : P.moves j fs U := Classical.not_imp.mp n
  exact .inr fun σ => (h.active_three mini fill t out σ).six mini out

theorem Panel.five_fixed (P : Panel G v x l f c)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (out : P.outBC j) (s : List V) (h : s.length ≤ 5)
    (m : ∀ a, P.liveGate j fs a → a ∈ s) : P.allFixed j fs := by
  rcases P.active_or_fixed mini fill t out with r|r
  · exact r
  obtain ⟨u,n,e,p⟩ := (r (fun _ => false)).vertices
  have w := n.length_le_of_subset (show u ⊆ s from fun a f => m a (p a f))
  omega

def Panel.activeBC (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (fs : List (Face V)) :=
  P.visibleBC Q R fs ∧ ConnectedLinks (Support.touches fs) fs ∧
    ∀ j, P.outBC j → P.allFixed j fs ∨ ∀ σ, P.activeSix j fs σ

theorem Panel.active_of_visible (mini : Surgery.minimum (cut G v) x fs)
    (fill : TriangleSpan (cut G v).edge) (m : P.visibleBC Q R fs) : P.activeBC Q R fs :=
  ⟨m,P.support_links m.1.1.1.1.1.2.1 mini,
    fun _ => P.active_or_fixed mini fill m.1.1.1.1.1.2.1⟩

theorem Trio.three_active (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) (fill : TriangleSpan (cut G v).edge) :
    ∃ ts, Surgery.minimum (cut G v) x ts ∧
      (P.activeBC Q R ts ∨ Q.activeBC R P ts ∨ R.activeBC P Q ts) := by
  obtain ⟨ts,mini,e⟩ := h.three_visible bad surf fill
  refine ⟨ts,mini,?_⟩
  exact e.imp (Panel.active_of_visible mini fill)
    (Or.imp (Panel.active_of_visible mini fill) (Panel.active_of_visible mini fill))

end Xinghan.Joint
