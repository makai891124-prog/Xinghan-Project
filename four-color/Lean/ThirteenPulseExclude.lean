import ThirteenPulseZero

/-! 总环量二必给出一条非零见证边，故单边控制不可能。 -/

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

open Pulse

open ViewPair (atAC atDB atAA atDA atCB atCC atCA)

theorem StarRun.Sole.witness_edge (h : run.Sole u z) (surf : Surface (cut G v).edge x fs) :
    ∃ r s n, n ≠ 0 ∧ run.hitCount fs u z r s n := by
  have take {r s : Bool} {a d : V} (f₀ : run.firstAt z r) (f₁ : run.lastAt z s)
      (p : run.steadyFirst u a r) (q : run.steadyLast u d s)
      (g : flow (linkTable fs u) a d ≠ 0) :
      ∃ r s n, n ≠ 0 ∧ run.hitCount fs u z r s n :=
    ⟨r,s,_,g,a,d,p.hit f₀,q.hit f₁,h.outer_flow fs p.1 q.1⟩
  let η : Bits G v x l c' := fun _ => false
  by_cases k : run.firstAt z true
  · by_cases l : run.lastAt z true
    · obtain ⟨_,_,p,q,g⟩ := h.main_edge surf (.inl k)
      exact take k l p q (Int.ne_of_lt g)
    have w : run.lastAt z false := ⟨η,h.last_else (surface_rim surf) l η⟩
    obtain ⟨_,_,p,q,_,g⟩ := h.last_edge surf (.inl k) w
    exact take k w p q (Int.ne_of_gt g)
  by_cases l : run.lastAt z true
  · have w : run.firstAt z false := ⟨η,h.first_else k η⟩
    obtain ⟨_,_,p,q,_,g⟩ := h.first_edge surf (.inr l) w
    exact take w l p q (Int.ne_of_gt g)
  obtain ⟨n,g,m⟩ := h.no_a_negative surf (fun a => a.elim k l)
  exact ⟨false,false,n,Int.ne_of_lt g,m⟩

theorem StarRun.Sole.impossible (h : run.Sole u z) (surf : Surface (cut G v).edge x fs)
    (t : P.tightRows) (lost : P.bothLost) (fill : TriangleSpan (cut G v).edge) : False := by
  have full : run.Coherent fs u z := ⟨h,surf,t,lost,fill⟩
  obtain ⟨_,_,_,n,m⟩ := h.witness_edge surf
  exact n (full.count_zero m)

theorem StarRun.no_pair (run : StarRun P Q R j p₀ q₀)
    (surf : Surface (cut G v).edge x fs) (t : P.tightRows)
    (lost : P.bothLost) (fill : TriangleSpan (cut G v).edge)
    (ne : u ≠ z) (only : ∀ a, P.onBit j a ↔ a = u ∨ a = z) : False := by
  rcases run.sole_of_pair ne only with h|h <;> exact h.impossible surf t lost fill

end Xinghan.Joint
