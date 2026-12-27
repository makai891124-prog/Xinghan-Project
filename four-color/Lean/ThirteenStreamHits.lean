import ThirteenStreamTransfer

/-! 两个读数各取自己的实际见证。沿非零邻边传到另一侧时，色名反转。 -/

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

def oneColor (r : Bool) := if r then A else D
def lastColor (r : Bool) := if r then A else B

def StarRun.firstHit (run : StarRun P Q R j p₀ q₀) (u z a : V) (r : Bool) :=
  P.constant_neighbor u a A ∧ ∃ η, P.history (run.ι η) a 1 = oneColor r ∧
    P.history (run.ι η) z 1 = oneColor r

def StarRun.lastHit (run : StarRun P Q R j p₀ q₀) (u z d : V) (r : Bool) :=
  P.constant_neighbor u d D ∧ ∃ η, P.history (run.ι η) d 7 = lastColor r ∧
    P.history (run.ι η) z 7 = lastColor r

theorem StarRun.Sole.first_flip (h : run.Sole u z) (rim : RimLaw (cut G v).edge x)
    (m : run.stays u z a b) (p : run.firstHit u z a i₀) :
    run.flip.firstHit z u b (!i₀) := by
  obtain ⟨c₀,η,p,q⟩ := p
  obtain ⟨ξ,k⟩ := h.forward rim η
  obtain ⟨χ,g⟩ := h.backward rim η
  rcases m η η ξ χ k g with ⟨_,r,f⟩|⟨x,_⟩
  · obtain ⟨y,s⟩ := f (p.trans q.symm)
    refine ⟨r,ξ,?_⟩
    change P.history (run.ι' ξ) b 1 = _ ∧ P.history (run.ι' ξ) u 1 = _
    cases i₀ <;> simp only [oneColor,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ite_true,ite_false] at p ⊢ <;> grind only
  exact nomatch P.chart.separate ((c₀.2 (run.ι η)).symm.trans (x.2 _))

theorem StarRun.Sole.last_flip (h : run.Sole u z) (rim : RimLaw (cut G v).edge x)
    (m : run.stays u z a b) (p : run.lastHit u z a i₀) :
    run.flip.lastHit z u b (!i₀) := by
  obtain ⟨c₀,η,p,q⟩ := p
  obtain ⟨ξ,k⟩ := h.forward rim η
  obtain ⟨χ,g⟩ := h.backward rim η
  rcases m η η ξ χ k g with ⟨x,_⟩|⟨_,r,f⟩
  · exact nomatch P.chart.separate ((c₀.2 (run.ι η)).symm.trans (x.2 _))
  obtain ⟨y,s⟩ := f (p.trans q.symm)
  refine ⟨r,χ,?_⟩
  change P.history (run.ι' χ) b 7 = _ ∧ P.history (run.ι' χ) u 7 = _
  cases i₀ <;> simp only [lastColor,Bool.not_true,Bool.not_false,Bool.false_eq_true,
    ite_true,ite_false] at p ⊢ <;> grind only

end Xinghan.Joint
