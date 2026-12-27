import ThirteenPathRung

/-! 逐边约束。只要一端落在 BC，下一步就进入固定 AD。 -/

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

variable {k : K G v x l c} {y : Joined V} {ts : List (Joined V)}

variable {m : K G v x l c'} {β γ : Bool}

variable {run : AdRun P Q j p₀ q₀} (line : AdLine run k m)
variable {η ρ : Bits G v x l c'}

theorem Frame.rung_link {a b : Frame} (g : a.good) (t : b.good) (e : a.link b)
    (ha : a.ad) (hb : b.ad) :
    (a.rung = 0 ∧ b.rung = 1) ∨ (a.rung = 1 ∧ b.rung = 0) ∨
      (a.rung = 3 ∧ b.rung = 3) := by
  have x := rung_ad g ha
  have y := rung_ad t hb
  have u := e.1 ha hb
  have v := e.2.2 (.inl ha) (.inl hb)
  simp only [la,ld,perimeter,anchoredAD] at *
  grind only

theorem Frame.rung_outer {a b : Frame} (g : a.good) (t : b.good) (v : a.bc)
    (h : b.perimeter) (r : (a.lb ∧ b.ld) ∨ (a.lc ∧ b.la)) :
    (a.rung = 2 ∧ b.rung = 1) ∨ (a.rung = 4 ∧ b.rung = 0) := by
  have z := rung_ad t h.1.1
  simp only [rung,lb,ld,lc,la,ad,bc,good] at *
  grind only

include line

theorem AdLine.ad_move (η : Bits G v x l c') (h : P.corridor Q m a b)
    (ha : (P.frame a).ad) (hb : (P.frame b).ad) :
    SameOrNext (P.frame a).rung (P.frame b).rung (run.signAt η a) (run.signAt η b) := by
  have l := Frame.rung_link (P.frame_good a) (P.frame_good b) (P.frame_link h.2.2.1) ha hb
  have v := run.parity_edge η h.2.2.1 ha hb (line.out _ h.1).1 (line.out _ h.2.1).1
  have t := line.opposite_C η h
  simp only [AdRun.signAt,SameOrNext,OneTick,unitOf]
  grind only

theorem AdLine.bc_move (eq : p₀ = q₀) (η : Bits G v x l c') (h : P.corridor Q m a b)
    (ha : (P.frame a).bc) :
    SameOrNext (P.frame a).rung (P.frame b).rung (run.signAt η a) (run.signAt η b) := by
  have step : Q.mStep m a b :=
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.resolve_left (fun g => (P.frame_good a).mp g.1 ha)⟩
  have v := line.enter eq step ha
  have c := line.opposite_C η h
  by_cases s : (P.frame b).side
  · have x := Frame.rung_bc (P.frame_good a) ha
    have y := Frame.rung_root (P.frame_good b) ⟨s,v⟩
    have u := line.via_D step ha ⟨s,v⟩ η
    have d : f A ≠ f D := fun e => nomatch P.chart.separate e
    simp only [AdRun.signAt,SameOrNext,OneTick,unitOf,AdRun.parityAt]
    grind only
  have x := Frame.rung_outer (P.frame_good a) (P.frame_good b) ha ⟨v,s⟩
    (line.via_outer step ha ⟨v,s⟩)
  simp only [AdRun.signAt,SameOrNext,OneTick,unitOf]
  grind only

theorem AdLine.move (eq : p₀ = q₀) (η : Bits G v x l c') (h : P.corridor Q m a b) :
    SameOrNext (P.frame a).rung (P.frame b).rung (run.signAt η a) (run.signAt η b) := by
  by_cases ha : (P.frame a).bc
  · exact line.bc_move eq η h ha
  by_cases hb : (P.frame b).bc
  · exact (line.bc_move eq η (Panel.corridor_rev h) hb).symm
  exact line.ad_move η h ((P.frame_good a).mpr ha) ((P.frame_good b).mpr hb)

end Xinghan.Joint
