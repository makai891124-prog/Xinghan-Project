import ThirteenStreamFixed

/-! 先确定物理坐标，再任取行号。两次传递在同一对真实邻边上同时成立。 -/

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

theorem Stream.of_entries {T : V → V → Prop} (len : L₀.length = R₀.length)
    (h : ∀ n (l : n < L₀.length) (r : n < R₀.length), T L₀[n] R₀[n]) :
    Parallel T L₀ R₀ := by
  induction L₀ generalizing R₀ with
  | nil =>
    cases R₀ with
    | nil => exact .nil
    | cons => simp at len
  | cons a u ih =>
    cases R₀ with
    | nil => simp at len
    | cons b v =>
      exact .cons (h 0 (by simp) (by simp))
        (ih (Nat.succ.inj len) fun n h₁ h₂ =>
          h (n+1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂))

def StarRun.stays (run : StarRun P Q R j p₀ q₀) (u z a b : V) :=
  ∀ η ε ξ χ, P.onlyEdge (run.ι η) (run.ι' ξ) u z → P.onlyEdge (run.κ' χ) (run.κ ε) u z →
    run.transport u z η ε ξ χ a b

theorem StarRun.Sole.stable_line (h : run.Sole u z) (surf : Surface (cut G v).edge x fs)
    (t : P.tightRows) (lost : P.bothLost) (fill : TriangleSpan (cut G v).edge)
    (m : P.mark σ u i₀ a) (n : P.mark σ z i₀ a) (r : Strand (shore fs u z) a L₀ b)
    (q : Strand (shore fs z u) a R₀ b) (mem : d ∈ a :: L₀) (g : P.held d) :
    Parallel (run.stays u z) (a :: L₀) (a :: R₀) := by
  have keep := h.first_held surf r mem g
  have left := h.held_strip surf r m keep
  have right := h.swap.held_strip surf q n keep
  obtain ⟨_,_,_,_,_,_,p⟩ := h.line_law (surface_rim surf) t lost fill left right
    (fun _ => false) (fun _ => false)
  refine Stream.of_entries p.length ?_
  intro i h₁ h₂ η ε ξ χ u₀ z₀
  exact (h.together (surface_rim surf) t lost fill u₀ z₀ left right).2.pos i h₁ h₂

theorem StarRun.Sole.flux_transfer (h : run.Sole u z) (surf : Surface (cut G v).edge x fs)
    (t : P.tightRows) (lost : P.bothLost) (fill : TriangleSpan (cut G v).edge)
    (n : flow (shore fs u z) a d ≠ 0) (g : P.held a) :
    ∃ b e, run.stays u z a b ∧ run.stays u z d e ∧
      flow (shore fs z u) b e = -flow (shore fs u z) a d := by
  obtain ⟨_,k⟩ := h.forward (surface_rim surf) (fun _ => false)
  apply (h.stream surf t k false).pass n
  intro u₀ z₀ i l s a₀ b₀ f r ma _
  exact h.stable_line surf t lost fill a₀ b₀ f r ma g

end Xinghan.Joint
