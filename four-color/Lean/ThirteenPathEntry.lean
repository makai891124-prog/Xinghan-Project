import ThirteenPathNext

/-! 支撑路从大块的 BC 点进入固定 AD 时，落在根区就只能读 D。 -/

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

theorem Panel.snap_came (P : Panel G v x l f c) (a : V) (σ : Bits G v x l c) :
    (P.snap σ a).root ↔ (P.frame a).root := by
  have t : (P.snap σ a).side = (P.frame a).root := rfl
  have h := P.snap_single σ a
  have u := P.snap_ad σ a
  exact ⟨fun r => t ▸ r.1,fun r => ⟨t.symm ▸ r,u.mpr r.2.1,h.2.1⟩⟩

def Frame.perimeter (y : Frame) := y.anchoredAD ∧ ¬y.side

theorem Frame.equivalent_perimeter {s t : Frame} (h : s.link t) (a : s.ad) (b : t.ad) :
    s.perimeter ↔ t.perimeter := by
  have u := h.1 a b
  have v := h.2.2 (.inl a) (.inl b)
  simp only [perimeter,anchoredAD]
  grind only

include line

theorem AdLine.via_D (h : Q.mStep m a b) (bc : (P.frame a).bc)
    (r : (P.frame b).root) (η : Bits G v x l c') :
    P.start (run.ι η) b = f D := by
  rcases bc with u|u
  · exact (P.snap_read _ _).2.2.2.mp (line.force_D h u η)
  have g := (line.force_prev h u η).resolve_left
    (fun z => z.2 ((P.snap_came _ _).mpr r))
  have d := (P.snap_sub _ _).2.2.2.2 g.1
  exact (P.ad_two (P.frame_ad.mp r.2.1) _).resolve_left
    (fun w => r.2.2 ⟨⟨_,w⟩,d⟩)

theorem AdLine.via_outer (h : Q.mStep m a b) (bc : (P.frame a).bc)
    (r : (P.frame b).perimeter) :
    ((P.frame a).lb ∧ (P.frame b).ld) ∨ ((P.frame a).lc ∧ (P.frame b).la) := by
  let η : Bits G v x l c' := fun _ => false
  have g (u : (P.frame a).b) := (P.snap_sub _ _).2.2.2.2 (line.force_D h u η)
  have s (u : (P.frame a).c) := (P.snap_sub _ _).2.1 ((line.force_prev h u η).resolve_right
    (fun w => r.2 (((P.snap_came _ _).mp w.2).1))).1
  simp only [Frame.lb,Frame.ld,Frame.lc,Frame.la,Frame.bc,Frame.perimeter,Frame.anchoredAD] at *
  grind only

end Xinghan.Joint
