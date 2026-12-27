import ThirteenSplitSync

/-! 永久分开的两个端点每一层都有只借用本分量 BC 点的内路。 -/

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


theorem Panel.binaryTriple.inside (p : P.binaryTriple j a d z)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (o : P.outBC j)
    (h : ∀ x, P.bloc j fs σ r₀ x ↔ x = a ∨ x = d ∨ x = z)
    (k : Bool) : P.innerWay j (Seen fs) σ k r₀ a z := by
  have u := (h a).mpr (.inl rfl)
  have w := (h z).mpr (.inr (.inr rfl))
  obtain ⟨x,y,s,r,b,n,i,g⟩ := u.separated w mini fill t o (p.1.symm σ k)
  have one := (h x).mp s
  have two := (h y).mp r
  have xz : x ≠ z := fun e => p.1.symm σ k (e ▸ b)
  have ya : y ≠ a := fun e => n (e.symm ▸ region.self _ _ (u.1.gate mini o).1.1)
  have ne : x ≠ y := fun e => n (e ▸ b)
  have ad := p.2.1.not_barred
  have dz := p.2.2.1.not_barred
  have xa : x = a := by grind only
  have yz : y = z := by grind only
  subst x y
  exact i

theorem Panel.binaryRing.paths (h : P.binaryRing j fs a b d e z u)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (o : P.outBC j) (six : ∀ σ, P.activeSix j fs σ)
    (small : Hexagon.small (Interface.trace fs (P.onBit j))) (σ : Bits G v x l c) :
    ∃ i, ∀ k, P.innerWay j (Seen fs) σ k i a z ∧
      P.innerWay j (Seen fs) σ k (!i) e b := by
  have s := h.both mini t o six small
  obtain ⟨i,m⟩ := P.ring_triad mini o six small h.1 σ
  obtain ⟨r,n⟩ := P.ring_triad mini o six small s.1 σ
  have g := (m a).mpr (.inl rfl)
  have l := (n b).mpr (.inr (.inr rfl))
  have ne : r ≠ i := by
    intro p
    have r₀ := Panel.current.colored mini o σ false (Int.ne_of_gt h.1.2.1)
    rw [P.axis_outer σ false _ g.2,P.axis_outer σ false _ l.2,p] at r₀
    contradiction
  rw [Bool.eq_not_of_ne ne] at n
  exact ⟨i,fun k => ⟨h.2.inside mini fill t o m k,s.2.inside mini fill t o n k⟩⟩

end Xinghan.Joint
