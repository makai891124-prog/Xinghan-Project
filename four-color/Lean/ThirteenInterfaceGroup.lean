import ThirteenInterfaceMark

/-! 沿同一分组图的真实通路，接触一对连通块的标记保持不变。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}

theorem Panel.mark_stable (P : Panel G v x l f c) (j : K G v x l c) :
    Interface.stable (cut G v) (mask c) (P.onBit j) := by
  intro a b e m
  have r : Reach (cut G v).edge c a b := (here _ _ _).step (.inl ⟨e,m⟩) trivial
  unfold onBit
  rw [BitFiber.tag_eq (lanePin x l) r]

theorem Panel.reach_stable (_P : Panel G v x l f c) (a : V) :
    Interface.stable (cut G v) (mask c) (Reach (cut G v).edge c a) := by
  intro i j e m
  have r : Reach (cut G v).edge c i j := (here _ _ _).step (.inl ⟨e,m⟩) trivial
  exact ⟨fun h => h.append r,fun h => h.append (Reduction.reverse_walk r)⟩

theorem Panel.off_cut (P : Panel G v x l f c) (j : K G v x l c)
    (m : Walk (joinedGraph G v x).edge (fun i => ¬P.onBit j i) a b) :
    Walk (cut G v).edge (fun i => ¬P.onBit j i) a b := by
  have r : Walk (cut G v).edge (fun i => ¬P.onBit j i) (x p) (x s) :=
    .step (.step (.start (P.control_off j p)) (.inr (P.wheel.edge t)) (P.control_off j t))
      (.inr (P.wheel.edge s)) (P.control_off j s)
  induction m with
  | start g => exact .start g
  | step _ e g ih =>
    rcases Reduction.undirect e with q|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ih.step (.inl q) g
    · exact ih.append r
    exact ih.append (Reduction.reverse_walk r)

theorem Panel.nearJ.same_group (m : P.nearJ j a) (n : P.nearJ j b)
    (fill : TriangleSpan (cut G v).edge)
    (way : Walk (joinedGraph G v x).edge (fun i => ¬P.onBit j i) a b) :
    Reach (cut G v).edge c a b := by
  obtain ⟨off,u,i,au⟩ := m
  obtain ⟨_,z,k,bz⟩ := n
  exact marked_exit fill (P.mark_stable j) (P.reach_stable a)
    (fun _ h r => off ((BitFiber.tag_eq (lanePin x l) r).trans h))
    (P.bit_walk i k) (P.off_cut j way) ((cut G v).symm au) ((cut G v).symm bz) (here _ _ _)
end Xinghan.Joint
