import ThirteenInterfaceCopy

/-! 保留起点的一项颜色，整片外部可达区在接合后保持原读数。 -/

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

theorem Panel.keep_side (P : Panel G v x l f c)
    (fill : TriangleSpan (cut G v).edge) (near : P.nearJ j a)
    (same : P.start σ a = P.start τ a)
    (path : Walk (joinedGraph G v x).edge (fun i => ¬P.onBit j i) a b) :
    P.start (P.copyNear j σ τ) b = P.start τ b := by
  cases g : tag (cut G v).edge (lanePin x l) c b with
  | none => simp [start,realize,g,BitFiber.read]
  | some i =>
    by_cases n : P.touched j i
    · exact P.same_reach (P.hit_reaches fill near n path g)
        ((near.agree (P.copy_agrees j σ τ)).symm.trans same)
    exact (P.at_tag g _ _).mpr (ite_eq_right n)

theorem Panel.bank.path (m : P.bank j σ k a b) :
    Walk (joinedGraph G v x).edge (fun i => ¬P.onBit j i) a b :=
  Fixed.stay_inside m (fun _ w => w.ends.1)

theorem Panel.bank.change_side (m : P.bank j σ k a b) (τ : Bits G v x l c)
    (eq : ∀ z, Walk (joinedGraph G v x).edge (fun i => ¬P.onBit j i) a z →
      P.start σ z = P.start τ z) : P.bank j τ k a b := by
  have h (z) (path : Walk (joinedGraph G v x).edge (fun i => ¬P.onBit j i) a z) :
      P.axis σ k z = P.axis τ k z := by
    apply (P.axis_read _ _ _ _).mpr
    have f₀ := (P.axis_read τ k (P.axis τ k z) z).mp rfl
    unfold Two at *
    rw [eq z path]
    exact f₀
  refine Fixed.stay_inside m fun i w => ⟨w.ends.1,?_⟩
  have g : Walk (joinedGraph G v x).edge (fun i => ¬P.onBit j i) a i :=
    Fixed.stay_inside w fun _ q => q.ends.1
  rw [←h i g,←h a (.start (Reduction.reverse_walk m).ends.1),w.ends.2]

theorem Panel.copy_bank (P : Panel G v x l f c) (fill : TriangleSpan (cut G v).edge)
    (near : P.nearJ j a) (same : P.start σ a = P.start τ a) :
    P.bank j (P.copyNear j σ τ) k a b ↔ P.bank j τ k a b :=
  ⟨fun m => m.change_side τ (fun _ => P.keep_side fill near same),
    fun m => m.change_side _ (fun _ p => (P.keep_side fill near same p).symm)⟩
end Xinghan.Joint
