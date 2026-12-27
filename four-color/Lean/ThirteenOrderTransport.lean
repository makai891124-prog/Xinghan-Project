import ThirteenOrderBridge

/-! 在同一对点列上比较两次互不要求相同的出发与返回。 -/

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


open Crossing
variable {S : List (V → Color)}

open Ordered
variable {i₀ : Bool} {L₀ R₀ : List V}

variable {δ : Bits G v x l c} {η : Bits G v x l c'} {ξ : Bits G v x l c''}
variable {run : StarRun P Q R j p₀ q₀}

theorem Ordered.Strip.sameMarks {E F : Bool → V → Prop}
    (g : Strip G E i₀ a L₀ d) (h : Strip G F i₀ b R₀ e) (m : L₀.length = R₀.length) :
    Parallel (fun y z => ∃ i, E i y ∧ F i z) (a :: L₀) (b :: R₀) := by
  induction g generalizing R₀ b with
  | stop k =>
    cases h with
    | stop f => exact .cons ⟨_,k,f⟩ .nil
    | step => simp at m
  | step g _ _ _ ih =>
    cases h with
    | stop => simp at m
    | step f _ _ h => exact .cons ⟨_,g,f⟩ (ih h (Nat.succ.inj m))

def StarRun.transport (run : StarRun P Q R j p₀ q₀) (u z : V)
    (η ε : Bits G v x l c') (ξ χ : Bits G v x l c'') (a b : V) :=
  (P.constant_neighbor u a A ∧ P.constant_neighbor z b A ∧
    (P.history (run.ι η) a 1 = P.history (run.ι η) z 1 →
      P.history (run.ι' ξ) b 1 = P.history (run.ι' ξ) u 1 ∧
      ((P.history (run.ι η) a 1 = A ∧ P.history (run.ι' ξ) b 1 = D) ∨
       (P.history (run.ι η) a 1 = D ∧ P.history (run.ι' ξ) b 1 = A)))) ∨
  (P.constant_neighbor u a D ∧ P.constant_neighbor z b D ∧
    (P.history (run.ι ε) a 7 = P.history (run.ι ε) z 7 →
      P.history (run.ι' χ) b 7 = P.history (run.ι' χ) u 7 ∧
      ((P.history (run.ι ε) a 7 = A ∧ P.history (run.ι' χ) b 7 = B) ∨
       (P.history (run.ι ε) a 7 = B ∧ P.history (run.ι' χ) b 7 = A))))

theorem StarRun.Sole.together (h : run.Sole u z) (rim : RimLaw (cut G v).edge x)
    (t : P.tightRows) (lost : P.bothLost) (fill : TriangleSpan (cut G v).edge)
    {ε : Bits G v x l c'} {χ : Bits G v x l c''}
    (k : P.onlyEdge (run.ι η) (run.ι' ξ) u z) (g : P.onlyEdge (run.κ' χ) (run.κ ε) u z)
    (left : Strip (cut G v) (P.fixedMark u) i₀ a L₀ b)
    (right : Strip (cut G v) (P.fixedMark z) i₀ a R₀ b) :
    L₀.length = R₀.length ∧ Parallel (run.transport u z η ε ξ χ) (a :: L₀) (a :: R₀) := by
  have hs := P.all_live_of_bad run.bad (run.κ ε)
  obtain ⟨ρ,m⟩ := P.rev_has hs hs
  obtain ⟨π,n⟩ := P.rev_has hs (P.all_live_of_bad run.bad (run.κ' χ))
  have e := P.prior_pair hs g (run.out u h.left.1).2 (run.out z h.right.1).2 m n
  obtain ⟨size,p⟩ := P.align_strips t h.edge k (P.mark_strip left _) (P.mark_strip right _)
  have q := ((P.reversePanel hs).align_strips (P.reverse_tight hs run.bad lost fill)
    h.edge e (h.reverse_strip hs m left) (h.swap.reverse_strip hs m right)).2
  refine ⟨size,((left.sameMarks right size).zip (p.zip q)).map ?_⟩
  rintro y w ⟨⟨i,g₁,g₂⟩,a₁,a₂⟩
  cases i
  · exact .inl ⟨g₁,g₂,P.transfer_read k (P.all_live_of_bad run.bad _)
      (P.all_live_of_bad run.bad _) a₁ (g₁.2 _)⟩
  exact .inr ⟨g₁,g₂,h.transfer_back rim hs m n e a₂ g₁ g₂⟩

end Xinghan.Joint
