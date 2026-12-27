import ThirteenOrderRead

/-! 只需一个例外点即可决定两列每一个 A 点的第一帧。 -/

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

theorem Panel.aa_first (P : Panel G v x l f c) (hs : P.live σ)
    (m : P.start σ a = f A) : P.history σ a 1 = A ∨ P.history σ a 1 = D := by
  have o := valid (pin := lanePin x l) P.proper σ
  have r := Fixed.role5_step P.wheel o.1 (Twin.chart_of_same P.chart o.2.1) hs.1 a 0 (by decide)
  change Roles.Step (P.history σ a 0) (P.history σ a 1) (P.acWay σ (x p) a) at r
  have read : f (P.history σ a 0) = P.start σ a := P.history_ink hs 0 (by decide) a
  rw [P.chart.separate (read.trans m)] at r
  unfold Roles.Step at r
  split at r
  · exact .inl (r.elim And.right (fun h => nomatch h.1))
  exact .inr r

theorem Panel.paired_read (P : Panel G v x l f c) (t : P.tightRows)
    (e : (cut G v).edge u z) (k : P.onlyEdge σ τ u z)
    (hs : P.live σ) (ht : P.live τ) (h : P.splitEnds σ u z d w)
    (m : P.outerSpoke σ u A a) (n : P.outerSpoke σ z A b)
    (p : Walk (joinedGraph G v x).edge (P.offEdge σ u z A C) a b) :
    (a = d ↔ b = w) ∧
    ((P.history σ a 1 = A ∧ P.history τ b 1 = D) ∨
     (P.history σ a 1 = D ∧ P.history τ b 1 = A)) := by
  have pair : pairs _ _ _ _ := P.last_matching t e k
  obtain ⟨_,_,_,r⟩ := pair.toRight a m
  obtain ⟨_,_,_,l'⟩ := pair.toLeft b n
  have eq : a = d ↔ b = w := by
    constructor
    · rintro rfl
      exact (r _ n p).trans (r _ h.2.1 h.2.2.1).symm
    rintro rfl
    exact (l' _ m (Reduction.reverse_walk p)).trans (l' _ h.1 (Reduction.reverse_walk h.2.2.1)).symm
  have n' : P.outerSpoke τ z A b := by
    have g := k.2.2.2.2 b
    have nu := p.ends.1
    have nz := p.ends.2.1
    exact ⟨n.1,(show P.start τ b = P.start σ b by grind only).trans n.2⟩
  have y := P.split_row t e k hs h m
  have y' := P.split_row t ((cut G v).symm e) (P.only_reverse k) ht (P.split_reverse k h) n'
  have r₁ := P.aa_first hs m.2
  have r₂ := P.aa_first ht n'.2
  have x₀ := P.split_reads k hs ht h
  exact ⟨eq,by grind only⟩

end Xinghan.Joint
