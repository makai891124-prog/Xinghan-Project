import ThirteenOrderSites

/-! 读 C 的端点和读 A 的邻点，在第一帧读成同色的条件。 -/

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

def Panel.unlikeRoot (P : Panel G v x l f c) (σ : Bits G v x l c) (u z a : V) :=
  P.outerSpoke σ u A a ∧ (P.acWay σ (x p) a ↔ ¬P.acWay σ (x p) z)

theorem Panel.c_one (P : Panel G v x l f c) (hs : P.live σ) (zc : P.start σ z = f C) :
    (P.acWay σ (x p) z ↔ P.history σ z 1 = D) ∧
    (¬P.acWay σ (x p) z ↔ P.history σ z 1 = A) := by
  have o := valid (pin := lanePin x l) P.proper σ
  have r := Fixed.role5_step P.wheel o.1 (Twin.chart_of_same P.chart o.2.1) hs.1 z 0 (by decide)
  change Roles.Step (P.history σ z 0) (P.history σ z 1) (P.acWay σ (x p) z) at r
  have read : f (P.history σ z 0) = P.start σ z := P.history_ink hs 0 (by decide) z
  rw [P.chart.separate (read.trans zc)] at r
  by_cases g : P.acWay σ (x p) z
  · simp [Roles.Step,g] at r
    simp [r,g]
  simp [Roles.Step,g,Shadow.rev] at r
  simp [r,g]

theorem Panel.unlike_read (P : Panel G v x l f c) (e : P.onlyEdge σ τ u z)
    (hs : P.live σ) (m : P.outerSpoke σ u A a) :
    P.unlikeRoot σ u z a ↔ P.history σ a 1 = P.history σ z 1 := by
  have h := P.ac_one hs m.2
  obtain ⟨q,r⟩ := P.c_one hs e.2.1
  have o := valid (pin := lanePin x l) P.proper σ
  have s := Fixed.role5_step P.wheel o.1 (Twin.chart_of_same P.chart o.2.1) hs.1 a 0 (by decide)
  change Roles.Step (P.history σ a 0) (P.history σ a 1) (P.acWay σ (x p) a) at s
  have read : f (P.history σ a 0) = P.start σ a := P.history_ink hs 0 (by decide) a
  rw [P.chart.separate (read.trans m.2)] at s
  simp only [unlikeRoot,m,true_and,Roles.Step,Shadow.rev] at *
  split at s <;> grind only

theorem Panel.unlike_of_split (P : Panel G v x l f c) (e : P.onlyEdge σ τ u z)
    (hs : P.live σ) (h : P.splitEnds σ u z a b) : P.unlikeRoot σ u z a := by
  have read {m n} (r : Walk (cut G v).edge (P.offEdge σ u z A C) m n) :
      P.acWay σ m n := Fixed.stay_inside r fun _ k => k.ends.2.2
  have more {m} (r : P.acWay σ m b) : P.acWay σ m z :=
    r.step (.inr h.2.1.1) (.inr e.2.1)
  refine ⟨h.1,?_⟩
  rcases P.split_real h with ⟨r,t⟩ | ⟨r,t⟩
  · exact ⟨fun _ q => P.roots_apart hs q (more (read t)),
      fun _ => Reduction.reverse_walk (read r)⟩
  exact ⟨fun k _ => P.roots_apart hs k (Reduction.reverse_walk (read r)),
    fun n => (n (more (read t))).elim⟩

end Xinghan.Joint
