import ThirteenPulseSteady

/-! 稳定读数与任意见证相遇时，所指的物理邻点唯一。 -/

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

variable {r s : Bool}

theorem StarRun.steadyFirst.hit (p : run.steadyFirst u a r)
    (k : run.firstAt z r) : run.firstHit u z a r := by
  obtain ⟨η,m⟩ := k
  exact ⟨p.1,η,p.2 η,m⟩

theorem StarRun.steadyLast.hit (p : run.steadyLast u a s)
    (k : run.lastAt z s) : run.lastHit u z a s := by
  obtain ⟨η,m⟩ := k
  exact ⟨p.1,η,p.2 η,m⟩

theorem StarRun.Sole.match_first (h : run.Sole u z) (rim : RimLaw (cut G v).edge x)
    (t : P.tightRows) (p : run.steadyFirst u a r) (k : run.firstHit u z b r) : a = b := by
  obtain ⟨c,η,i,j⟩ := k
  exact h.first_once rim t η p.1 c ((p.2 η).trans j.symm) (i.trans j.symm)

theorem StarRun.Sole.match_last (h : run.Sole u z) (rim : RimLaw (cut G v).edge x)
    (lost : P.bothLost) (fill : TriangleSpan (cut G v).edge)
    (p : run.steadyLast u a s) (k : run.lastHit u z b s) : a = b := by
  obtain ⟨c,η,i,j⟩ := k
  exact h.last_once rim lost fill η p.1 c ((p.2 η).trans j.symm) (i.trans j.symm)

theorem StarRun.Sole.outer_flow (h : run.Sole u z) (fs : List (Face V))
    (p : P.constant_neighbor u a A) (q : P.constant_neighbor u d D) :
    flow (shore fs u z) a d = flow (linkTable fs u) a d := by
  let η : Bits G v x l c' := fun _ => false
  have c : P.start (run.ι η) z = f C := by
    obtain ⟨ε,m⟩ := h.cyan.1
    exact (P.row_const run.h h.right.1 η ε).trans m
  apply keep_flow
  · intro g
    subst a
    exact nomatch P.chart.separate ((p.2 (run.ι η)).symm.trans c)
  intro g
  subst d
  exact nomatch P.chart.separate ((q.2 (run.ι η)).symm.trans c)

theorem StarRun.Sole.record {n : Int} (h : run.Sole u z)
    (surf : Surface (cut G v).edge x fs) (t : P.tightRows)
    (lost : P.bothLost) (fill : TriangleSpan (cut G v).edge)
    (p : run.steadyFirst u a r) (q : run.steadyLast u d s) (k : run.hitCount fs u z r s n) :
    flow (linkTable fs u) a d = n := by
  obtain ⟨a',d',v,w,e⟩ := k
  obtain rfl := h.match_first (surface_rim surf) t p v
  obtain rfl := h.match_last (surface_rim surf) lost fill q w
  exact (h.outer_flow fs p.1 q.1).symm.trans e

end Xinghan.Joint
