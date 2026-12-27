import ThirteenFanOrder

/-! BD 在每一行接通。改用另一行的 BD 作横路。 -/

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

variable {i₁ i₂ i₃ i₄ i₅ i₆ : V} {k₁ k₂ k₃ k₄ k₅ k₆ : V}
variable {y m n : V} {δ : Bits G v x l c}


theorem road_in_graph {T : V → Prop} (h : Walk (cut G v).edge T u z) :
    Walk G.edge T u z := by
  induction h with
  | start m => exact .start m
  | step _ e k ih => exact ih.step (.inl (Reduction.undirect e).1) k

theorem Panel.bd_from_q (P : Panel G v x l f c) (all : P.allCross)
    (hs : P.live σ) (mem : a ∈ l) (bd : Two (P.start σ) (f B) (f D) a) :
    Link (cut G v).edge (P.start σ) (f B) (f D) (x q) a := by
  obtain ⟨o,way⟩ := all σ _ _ P.ad_bits.2.1.symm a mem bd
  have k := way.ends
  have ch := Twin.chart_of_same P.chart (valid (pin := lanePin x l) P.proper σ).2.1
  have read : P.start σ (x o) = f (Shadow.raw o) := by
    have h := ch.read o
    cases o <;> exact h
  have allowed := k.imp (fun h => ch.separate (read.symm.trans h))
    (fun h => ch.separate (read.symm.trans h))
  have back := Reduction.reverse_walk way
  cases o with
  | t => exact (P.bd_walk hs).append back
  | q => exact back
  | p | r | s => simp [Shadow.raw] at allowed

theorem Panel.bd_join_d (P : Panel G v x l f c) (all : P.allCross)
    (hs : P.live σ) (h : P.constant_neighbor u w D) (k : P.constant_neighbor u d D) :
    Link (cut G v).edge (P.start σ) (f B) (f D) w d := by
  have one := P.bd_from_q all hs (P.finite.2 _ _ h.1).1 (.inr (h.2 σ))
  have two := P.bd_from_q all hs (P.finite.2 _ _ k.1).1 (.inr (k.2 σ))
  exact (Reduction.reverse_walk one).append two

theorem Panel.root_avoids_bd (P : Panel G v x l f c)
    (pair : P.onlyEdge σ τ u z) (away : ¬ P.acWay σ m z)
    (path : P.acWay σ m a) (bd : Two (P.start τ) (f B) (f D) a) : False := by
  have ne : a ≠ z := fun h => away (h ▸ path)
  exact P.ac_bd_disjoint (P.gain_at pair (Walk.ends path) ne) bd

theorem Panel.root_link (P : Panel G v x l f c) (p : P.acWay σ m a)
    (q : P.acWay σ m b) : Walk G.edge (P.acWay σ m) a b := by
  have left : Walk (cut G v).edge (P.acWay σ m) m a :=
    Fixed.stay_inside p (fun _ e => e)
  have right : Walk (cut G v).edge (P.acWay σ m) m b :=
    Fixed.stay_inside q (fun _ e => e)
  exact road_in_graph ((Reduction.reverse_walk left).append right)

end Xinghan.Joint
