import ThirteenInterfaceGroup

/-! 在点上接合两份实现。一次性照抄所有接触控制分量的外邻点所属自由位。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}

def Panel.touched (P : Panel G v x l f c) (j i : K G v x l c) :=
  ∃ a, P.nearJ j a ∧ P.onBit i a

noncomputable def Panel.copyNear (P : Panel G v x l f c) (j : K G v x l c)
    (σ τ : Bits G v x l c) : Bits G v x l c :=
  fun i => if P.touched j i then σ i else τ i

theorem Panel.copy_agrees (P : Panel G v x l f c) (j : K G v x l c)
    (σ τ : Bits G v x l c) : P.agreeNear j σ (P.copyNear j σ τ) := by
  intro a p r
  cases h : tag (cut G v).edge (lanePin x l) c a with
  | none => simp [start,realize,h,BitFiber.read]
  | some i =>
    apply (P.at_tag h _ _).mpr
    exact (ite_eq_left (show P.touched j i from ⟨a,⟨p,r⟩,h⟩)).symm

theorem Panel.same_reach (P : Panel G v x l f c) (g : Reach (cut G v).edge c a b)
    (h : P.start σ a = P.start τ a) : P.start σ b = P.start τ b := by
  have eq := BitFiber.tag_eq (lanePin x l) g
  cases m : tag (cut G v).edge (lanePin x l) c a with
  | none =>
    rw [m] at eq
    simp [start,realize,←eq,BitFiber.read]
  | some i =>
    exact (P.at_tag (eq.symm.trans m) σ τ).mpr ((P.at_tag m σ τ).mp h)

theorem Panel.hit_reaches (P : Panel G v x l f c)
    (fill : TriangleSpan (cut G v).edge) (near : P.nearJ j a) (n : P.touched j i)
    (path : Walk (joinedGraph G v x).edge (fun v => ¬P.onBit j v) a b)
    (on : P.onBit i b) : Reach (cut G v).edge c a b := by
  obtain ⟨d,m,q⟩ := n
  have ne : i ≠ j := fun f => m.1 (f ▸ q)
  have way : Walk (joinedGraph G v x).edge (fun v => ¬P.onBit j v) b d := by
    apply keep_walk (G := cut G v) (H := joinedGraph G v x) (fun _ _ e => .inl e)
    exact Fixed.stay_inside (P.bit_walk on q)
      fun _ w p => ne (Option.some.inj (w.ends.symm.trans p))
  exact (near.same_group m fill (path.append way)).append (P.on_path q on)
end Xinghan.Joint
