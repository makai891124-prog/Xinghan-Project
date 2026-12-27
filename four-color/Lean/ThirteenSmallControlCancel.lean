import ThirteenSmallControlFort

/-! 三点分量一旦出现这种内外接触，所有 AD 对边都无法正反抵消。 -/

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


def Panel.noCancel (P : Panel G v x l f c) (j : K G v x l c) (fs : List (Face V)) :=
  ∀ d e, (d,e) ∈ Interface.trace fs (P.onBit j) → (e,d) ∉ Interface.trace fs (P.onBit j)

theorem Panel.bothInside.survive (h : P.bothInside j (Seen fs) σ a)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (o : P.outBC j) (small : covered3 (fun i => Seen fs i ∧ P.onBit j i))
    (ab : a ≠ b) (na : P.nearJ j a) (nb : P.nearJ j b) (vis : ∃ w, Seen fs w ∧ P.onBit j w ∧ (cut G v).edge w b)
    (g : P.bank j σ k a b) :
    P.noCancel j fs := by
  obtain ⟨u,w,su,sw,on,win,ua,wb,uw,s,n⟩ := h.fork t o ab vis g
  have path := BoundaryCore.keep_visible P.wheel mini (P.control_off j)
    su sw (P.bit_walk on win)
  intro d e m ll
  obtain ⟨x₀,p,r,_,fd,fe⟩ := mem_belt.mp m
  obtain ⟨y,q,j₀,_⟩ := mem_belt.mp ll
  have xy : x₀ ≠ y := fun l => no_reverse mini (rim_clean P.wheel) p (l.symm ▸ q)
  have no := no_fourth P.wheel mini p (corner.of_face mini.1 q).flip
  have pair := small.pair path uw n ⟨⟨_,_,p⟩,r⟩ ⟨⟨_,_,q⟩,j₀⟩ xy no
  obtain ⟨xd,de,ex⟩ := read_cyclic mini.1 p
  obtain ⟨ye,_,dy⟩ := read_cyclic mini.1 q
  have xe := (cut G v).symm ex
  have yd := (cut G v).symm dy
  have ne : P.start σ d ≠ P.start σ e := (valid (pin := lanePin x l) P.proper σ).1 _ _ de
  have ad := P.ad_two (P.frame_ad.mp ((P.adjacent_row o r xd).resolve_left fd).1) σ
  have ae := P.ad_two (P.frame_ad.mp ((P.adjacent_row o r xe).resolve_left fe).1) σ
  have pa := na.outer o σ k
  have pb := Panel.bank.end_color g nb o
  have sel : P.start σ d = f (outerInk (P.axis σ k a)) ∨
      P.start σ e = f (outerInk (P.axis σ k a)) := by
    cases P.axis σ k a <;> simp only [outerInk] <;> grind only
  rcases sel with f|f
  · exact P.inner_four fill t o ab na pa pb f on win s ua wb (by grind only) (by grind only) σ k g
  exact P.inner_four fill t o ab na pa pb f on win s ua wb (by grind only) (by grind only) σ k g

end Xinghan.Joint
