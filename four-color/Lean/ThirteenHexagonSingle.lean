import ThirteenHexagonFace

/-! 固定两处外部连通块后，正反两个方向都只有一条正向余边。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible Hexagon

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


theorem Panel.current.realizes (mini : Surgery.minimum (cut G v) x fs)
    (t : P.tightRows) (out : P.outBC j)
    (h : P.edgePort j fs U) (g : P.edgePort j fs W)
    (p : 0 < P.current j fs U.2.1 U.2.2) (q : 0 < P.current j fs W.2.1 W.2.2)
    (r : P.bank j σ k U.2.1 W.2.2) (s : P.bank j σ k U.2.2 W.2.1) :
    P.mates j fs σ k U W := by
  obtain ⟨a,_,b⟩ := read_cyclic mini.1 h.2.2.2
  obtain ⟨c,_,d⟩ := read_cyclic mini.1 g.2.2.2
  refine ⟨h,g,g.1,?_,(cut G v).symm d,c,r,s⟩
  intro z
  rw [←z] at c d
  have m := P.bank_unique t out h.1 a ((cut G v).symm d) r
  have n := P.bank_unique t out h.1 ((cut G v).symm b) c s
  rw [←m,←n] at q
  unfold current at *
  have := flow_skew (Interface.trace fs (P.onBit j)) U.2.1 U.2.2
  omega

theorem Panel.current.single (mini : Surgery.minimum (cut G v) x fs)
    (t : P.tightRows) (out : P.outBC j)
    (p : 0 < P.current j fs a b) (q : 0 < P.current j fs d e)
    (r : P.bank j σ k a d) (s : P.bank j σ k b e) :
    a = d ∧ b = e := by
  obtain ⟨u,h⟩ := Panel.current.face mini p
  obtain ⟨z,g⟩ := Panel.current.face mini q
  obtain ⟨W,m⟩ := h.has_mate mini t out σ k
  have n := m.shared mini t out p
  have y := Panel.current.realizes mini t out g m.2.1 q n
    (region.trans (region.symm r) m.2.2.2.2.2.2.1)
    (region.trans (region.symm s) m.2.2.2.2.2.2.2)
  have := (m.swap mini.1).unique mini t out (y.swap mini.1)
  exact Prod.mk.inj (Prod.mk.inj this).2

end Xinghan.Joint
