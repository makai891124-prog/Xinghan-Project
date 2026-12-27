import ThirteenSmallControlBoth

/-! 同色控制点在两端之间形成的四步内路，会永久封住外部连通。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


theorem Panel.inner_four (P : Panel G v x l f c)
    (fill : TriangleSpan (cut G v).edge) (t : P.tightRows) (o : P.outBC j)
    (ab : a ≠ b) (na : P.nearJ j a)
    (pa : P.start σ a = f (outerInk r₀)) (pb : P.start σ b = f (outerInk r₀))
    (pd : P.start σ d = f (outerInk r₀))
    (hu : P.onBit j u) (hw : P.onBit j w) (same : P.start σ u = P.start σ w)
    (ua : (cut G v).edge u a) (wb : (cut G v).edge w b)
    (ud : (cut G v).edge u d) (wd : (cut G v).edge w d) :
    P.barred j a b := by
  have q := P.bit_two (j := j) (fun _ h => (o _ h).1) σ u hu
  have r : ∃ k, P.start σ u = f (innerInk k r₀) := by
    cases r₀ <;> rcases q with z|z
    · exact ⟨false,z⟩
    · exact ⟨true,z⟩
    · exact ⟨true,z⟩
    exact ⟨false,z⟩
  obtain ⟨k,e⟩ := r
  have x₀ := P.via_control hu e pa pd ua ud
  have y := P.via_control hw (same.symm.trans e) pd pb wd wb
  have z : P.innerWay j (fun _ => True) σ k r₀ a b := Walk.append x₀ y
  exact z.barrier fill t o ab na pa

theorem Panel.bothInside.fork (h : P.bothInside j M σ a)
    (t : P.tightRows) (o : P.outBC j) (ab : a ≠ b)
    (nb : ∃ w, M w ∧ P.onBit j w ∧ (cut G v).edge w b) (g : P.bank j σ k a b) :
    ∃ u w, M u ∧ M w ∧ P.onBit j u ∧ P.onBit j w ∧ (cut G v).edge u a ∧ (cut G v).edge w b ∧
      u ≠ w ∧ P.start σ u = P.start σ w ∧ ¬(cut G v).edge u w := by
  obtain ⟨w,q₀,p,wb⟩ := nb
  obtain ⟨u,k₀,q,s,f⟩ := h _ p
  have n : u ≠ w := by rintro rfl; exact ab (P.bank_unique t o q f wb g)
  exact ⟨u,w,k₀,q₀,q,p,f,wb,n,s,fun r => (valid (pin := lanePin x l) P.proper σ).1 _ _ r s⟩

end Xinghan.Joint
