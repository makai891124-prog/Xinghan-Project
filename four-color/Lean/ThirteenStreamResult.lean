import ThirteenStreamHits

/-! 同一条边上两个时刻的读数可分别见证，净次数必须逐值匹配。 -/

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

def StarRun.hitCount (run : StarRun P Q R j p₀ q₀) (fs : List (Face V))
    (u z : V) (r s : Bool) (n : Int) :=
  ∃ a d, run.firstHit u z a r ∧ run.lastHit u z d s ∧ flow (shore fs u z) a d = n

theorem StarRun.Sole.reverse_count (h : run.Sole u z) (surf : Surface (cut G v).edge x fs)
    (t : P.tightRows) (lost : P.bothLost) (fill : TriangleSpan (cut G v).edge)
    {r s : Bool} {n : Int} (ne : n ≠ 0) (k : run.hitCount fs u z r s n) :
    run.flip.hitCount fs z u (!r) (!s) (-n) := by
  obtain ⟨a,d,first,last,e⟩ := k
  obtain ⟨b,g,w,v,eq⟩ := h.flux_transfer surf t lost fill (ne ∘ e.symm.trans)
    (P.neighbor_held first.1)
  exact ⟨b,g,h.first_flip (surface_rim surf) w first,h.last_flip (surface_rim surf) v last,
    eq.trans (congrArg Neg.neg e)⟩

theorem StarRun.Sole.count_iff (h : run.Sole u z) (surf : Surface (cut G v).edge x fs)
    (t : P.tightRows) (lost : P.bothLost) (fill : TriangleSpan (cut G v).edge)
    (r s : Bool) (n : Int) (ne : n ≠ 0) :
    run.hitCount fs u z r s n ↔ run.flip.hitCount fs z u (!r) (!s) (-n) := by
  refine ⟨h.reverse_count surf t lost fill ne,?_⟩
  intro k
  have p := h.swap.reverse_count surf t lost fill (Int.neg_ne_zero.mpr ne) k
  rw [Bool.not_not,Bool.not_not,Int.neg_neg] at p
  exact p

end Xinghan.Joint
