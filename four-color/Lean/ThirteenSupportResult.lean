import ThirteenSupportCross

/-! 在同一张最短表内实现所有分组的同层通路。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


def Panel.visible_routes (P : Panel G v x l f c) (fs : List (Face V)) :=
  (∀ a b, Seen fs a → Seen fs b → (cut G v).edge a b →
    mask c a ≠ mask c b → Support.touches fs a b) ∧
  (∀ σ k i a b, Seen fs a → Seen fs b → P.lane σ k i a → P.lane σ k i b →
    Walk (Support.support (joinedGraph G v x) (cap x fs)).edge (P.lane σ k i) a b) ∧
  (∀ j, P.outBC j → ∀ σ τ k k' a b, P.jump j σ τ k k' a b →
    P.sameClasses j σ τ → Seen fs a → Seen fs b →
    P.splice j τ k' (P.axis τ k' a) (Seen fs) a b)

theorem Panel.supported_routes (P : Panel G v x l f c) (mini : Surgery.minimum (cut G v) x fs)
    (t : P.tightRows) : P.visible_routes fs :=
  ⟨fun _ _ => P.cross_on_table t mini,fun _ _ _ _ _ => P.visible_path t mini,
    fun _ o _ _ _ _ _ _ h => h.visible mini t o⟩

def Panel.visibleBC (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (fs : List (Face V)) :=
  P.globalBC Q R fs ∧ P.visible_routes fs

theorem Panel.visible_of_global (mini : Surgery.minimum (cut G v) x fs)
    (m : P.globalBC Q R fs) : P.visibleBC Q R fs :=
  ⟨m,P.supported_routes mini m.1.1.1.1.2.1⟩

theorem Trio.three_visible (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) (fill : TriangleSpan (cut G v).edge) :
    ∃ ts, Surgery.minimum (cut G v) x ts ∧
      (P.visibleBC Q R ts ∨ Q.visibleBC R P ts ∨ R.visibleBC P Q ts) := by
  obtain ⟨ts,mini,e⟩ := h.three_global bad surf fill
  refine ⟨ts,mini,?_⟩
  exact e.imp (Panel.visible_of_global mini)
    (Or.imp (Panel.visible_of_global mini) (Panel.visible_of_global mini))

end Xinghan.Joint
