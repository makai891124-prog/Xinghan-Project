import ThirteenSplitIsolated

/-! 某一行同色集合内有永久分离对和可能连接对，则每次划分都只能部分相连。 -/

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


theorem Panel.barred.symm (h : P.barred j a b) : P.barred j b a :=
  fun σ k p => h σ k (region.symm p)

theorem Panel.barred.not_refl (h : P.barred j a a) (m : P.nearJ j a) : False :=
  h (fun _ => false) false (region.self _ _ m.1)

def Panel.openPair (P : Panel G v x l f c) (j : K G v x l c) (a b : V) :=
  ∃ σ k, P.bank j σ k a b

theorem Panel.openPair.symm (p : P.openPair j a b) : P.openPair j b a := by
  obtain ⟨σ,k,g⟩ := p
  exact ⟨σ,k,region.symm g⟩

theorem Panel.openPair.not_barred (p : P.openPair j a b) : ¬P.barred j a b := by
  obtain ⟨σ,k,g⟩ := p
  exact fun h => h σ k g

theorem Panel.closed_pair (P : Panel G v x l f c) (h : ¬P.openPair j a b) : P.barred j a b :=
  fun σ k g => h ⟨σ,k,g⟩

def Panel.triadSet (P : Panel G v x l f c) (j : K G v x l c) (fs : List (Face V))
    (a b z : V) :=
  ∀ σ, ∃ i, ∀ x, P.bloc j fs σ i x ↔ x = a ∨ x = b ∨ x = z

theorem Panel.triadSet.any (h : P.triadSet j fs a b z)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (o : P.outBC j) (ab : a ≠ b) (p : P.openPair j a b)
    (σ : Bits G v x l c) (k : Bool) :
    P.bank j σ k a b ∨ P.bank j σ k b z ∨ P.bank j σ k z a := by
  obtain ⟨i,r⟩ := h σ
  have x := (r a).mpr (.inl rfl)
  have y := (r b).mpr (.inr (.inl rfl))
  obtain ⟨u,w,s,d,n,g⟩ := x.any_pair y mini fill t o ab p.not_barred k
  have v : P.bank j σ k w u := region.symm g
  have := (r u).mp s
  have := (r w).mp d
  grind only

end Xinghan.Joint
