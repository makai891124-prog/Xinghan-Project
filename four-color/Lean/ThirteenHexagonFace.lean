import ThirteenHexagonCurrent

/-! 把正向余边唯一还原为一张实际面。 -/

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


theorem Panel.current.face (mini : Surgery.minimum (cut G v) x fs)
    (p : 0 < P.current j fs a b) :
    ∃ u, P.edgePort j fs (u,a,b) := by
  obtain ⟨m,_⟩ := (exposed P.wheel mini).mp p
  obtain ⟨u,f,i,_,ha,hb⟩ := mem_belt.mp m
  exact ⟨u,i,ha,hb,f⟩

theorem Panel.mates.shared (mini : Surgery.minimum (cut G v) x fs)
    (t : P.tightRows) (out : P.outBC j) (g : P.mates j fs σ k U W)
    (p : 0 < P.current j fs U.2.1 U.2.2) :
    0 < P.current j fs W.2.1 W.2.2 := by
  apply forward_pos (mem_belt.mpr ⟨_,g.2.1.2.2.2,g.2.1.1,trivial,g.2.1.2.1,g.2.1.2.2.1⟩)
  intro e
  obtain ⟨z,r,m,_,s,l⟩ := mem_belt.mp e
  have n : W.1 ≠ z :=
    fun h => no_reverse mini (rim_clean P.wheel) g.2.1.2.2.2 (h.symm ▸ r)
  obtain ⟨a,_,b⟩ := read_cyclic mini.1 r
  have h : P.mates j fs σ k W (z,W.2.2,W.2.1) :=
    ⟨g.2.1,⟨m,s,l,r⟩,m,n,(cut G v).symm b,a,region.self _ _ l,region.self _ _ s⟩
  have u := (g.swap mini.1).unique mini t out h
  subst U
  exact (exposed P.wheel mini |>.mp p).2
    (mem_belt.mpr ⟨_,g.2.1.2.2.2,g.2.1.1,trivial,l,s⟩)

theorem Panel.current.partner (mini : Surgery.minimum (cut G v) x fs)
    (t : P.tightRows) (out : P.outBC j)
    (p : 0 < P.current j fs a b) (σ : Bits G v x l c) (k : Bool) :
    ∃ d e, 0 < P.current j fs e d ∧ P.bank j σ k a d ∧ P.bank j σ k b e := by
  obtain ⟨u,f⟩ := Panel.current.face mini p
  obtain ⟨W,g⟩ := f.has_mate mini t out σ k
  exact ⟨_,_,g.shared mini t out p,g.2.2.2.2.2.2⟩

end Xinghan.Joint
