import ThirteenSignalClock

/-! 两列首帧来自同一分组。根区的 AD 色固定，同组相邻点的色名互换。 -/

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

open Fifteen
variable {η ρ : Bits G v x l c'} {s t : Prop}

def Fifteen.Phase.turn (u : Phase) : Phase := ⟨u.g,u.r,u.q ↔ u.r,u.p ↔ u.r,u.s⟩

theorem Fifteen.Phase.turn_stable {u : Phase} (h : u.stable) : u.turn.stable := by
  simp only [stable,turn] at *
  grind only

theorem Fifteen.Phase.turn_beside {u v : Phase} (h : u.beside v) : u.turn.beside v.turn := by
  simp only [beside,turn] at *
  grind only

theorem Fifteen.Phase.turn_in (u : Phase) : u.turn.inward = u.first := by
  have e : ((u.p ↔ u.r) ↔ u.r) = u.p := propext (by grind only)
  simp only [inward,turn,first,e]

def Panel.duoLow (P : Panel G v x l f c) (σ : Bits G v x l c) (a : V) :=
  (P.snap σ a).a ∨ (P.snap σ a).b

def Panel.phaseOf (P : Panel G v x l f c) (σ τ : Bits G v x l c) (a : V) (s : Prop) : Phase :=
  ⟨(P.frame a).ad,(P.frame a).root,P.duoLow σ a,P.duoLow τ a,s⟩

theorem Panel.phase_stable (P : Panel G v x l f c)
    (σ τ : Bits G v x l c) (a : V) (s : Prop) : (P.phaseOf σ τ a s).stable := by
  have k := P.snap_sub σ a
  have r := P.snap_sub τ a
  have u := P.frame_good a
  simp only [phaseOf,Phase.stable,duoLow,Frame.root,Frame.subset,Frame.good,Frame.ad,Frame.bc] at *
  grind only

theorem Panel.adj_low (P : Panel G v x l f c) (σ : Bits G v x l c)
    (e : (cut G v).edge a b) (eq : (P.frame a).ad ↔ (P.frame b).ad) :
    P.duoLow σ a ↔ ¬ P.duoLow σ b := by
  have h := P.snap_single σ a
  have t := P.snap_single σ b
  have g := (P.snap_ad σ a).trans (eq.trans (P.snap_ad σ b).symm)
  have v := P.snap_across σ e
  simp only [duoLow,Frame.single,Frame.good,Frame.across,Frame.ad,Frame.bc] at *
  grind only

theorem Panel.phase_edge (P : Panel G v x l f c) (σ τ : Bits G v x l c)
    (e : (cut G v).edge a b) :
    (P.phaseOf σ τ a s).beside (P.phaseOf σ τ b t) := by
  intro k
  refine ⟨?_,P.adj_low σ e k,P.adj_low τ e k⟩
  change (P.frame a).ad ↔ (P.frame b).ad at k
  have h := P.frame_link e
  change (P.frame a).root ↔ (P.frame b).root
  simp only [Frame.root,Frame.link,Frame.roam,Frame.ad] at *
  grind only

end Xinghan.Joint
