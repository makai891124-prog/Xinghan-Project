import ThirteenOrderBoth

/-! 同一行中，能和对端同读的 A 邻点至多一个，D 邻点也至多一个。 -/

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

theorem StarRun.Sole.first_once (h : run.Sole u z) (rim : RimLaw (cut G v).edge x)
    (t : P.tightRows) (η : Bits G v x l c')
    (a₀ : P.constant_neighbor u a A) (b₀ : P.constant_neighbor u b A)
    (e : P.history (run.ι η) a 1 = P.history (run.ι η) z 1)
    (f₀ : P.history (run.ι η) b 1 = P.history (run.ι η) z 1) : a = b := by
  obtain ⟨ξ,k⟩ := h.forward rim η
  have live := P.all_live_of_bad run.bad (run.ι η)
  exact P.unlike_unique t h.edge k
    ((P.unlike_read k live ⟨(cut G v).symm a₀.1,a₀.2 _⟩).mpr e)
    ((P.unlike_read k live ⟨(cut G v).symm b₀.1,b₀.2 _⟩).mpr f₀)

theorem StarRun.Sole.last_once (h : run.Sole u z) (rim : RimLaw (cut G v).edge x)
    (lost : P.bothLost) (fill : TriangleSpan (cut G v).edge) (η : Bits G v x l c')
    (a₀ : P.constant_neighbor u a D) (b₀ : P.constant_neighbor u b D)
    (e : P.history (run.ι η) a 7 = P.history (run.ι η) z 7)
    (f₀ : P.history (run.ι η) b 7 = P.history (run.ι η) z 7) : a = b := by
  obtain ⟨ξ,k⟩ := h.backward rim η
  have hs := P.all_live_of_bad run.bad (run.κ η)
  obtain ⟨ρ,m⟩ := P.rev_has hs hs
  obtain ⟨π,n⟩ := P.rev_has hs (P.all_live_of_bad run.bad (run.κ' ξ))
  have p := P.prior_pair hs k (run.out u h.left.1).2 (run.out z h.right.1).2 m n
  exact (P.reversePanel hs).unlike_unique (P.reverse_tight hs run.bad lost fill) h.edge p
    ((h.seven_reverse rim hs m a₀).mpr e) ((h.seven_reverse rim hs m b₀).mpr f₀)

end Xinghan.Joint
