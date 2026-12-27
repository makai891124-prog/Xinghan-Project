import ThirteenCrossUnique

/-! 大块每份实现中的四层接根同时取等。无需预设分组恰为三块。 -/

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

def Panel.tightRows (P : Panel G v x l f c) :=
  v ∉ l ∧ ∀ σ : Bits G v x l c,
    anchors (cut G v) l x f (P.start σ) ∧
    mass (cut G v) (mask (P.start σ)) l + 10 = 4 * l.length ∧
    (∀ a b, (cut G v).edge a b → mask (P.start σ) a ≠ mask (P.start σ) b →
      ¬anchors (skip (cut G v) a b) l x f (P.start σ)) ∧
    noBypass (cut G v) (P.start σ)

theorem Panel.tight_of_links (P : Panel G v x l f c)
    (fill : TriangleSpan (cut G v).edge) (all : P.allCross)
    (live : ∀ σ, P.live σ) : P.tightRows := by
  have off := Crossing.off_center P.wheel (s := l) (d₁ := P.start (fun _ => false))
    (all (fun _ => false))
  refine ⟨off,?_⟩
  intro σ
  have ok := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart ok.2.1
  have a := link_roots P.wheel ch P.pair (s := l) (all σ) (P.bd_walk (live σ))
  exact ⟨a,exact_budget P.wheel fill P.finite off ok.1 ch P.pair a⟩

theorem Panel.half_forest (P : Panel G v x l f c)
    (bad : ¬DoubleUse G v) (rim : RimLaw (cut G v).edge x)
    (fill : TriangleSpan (cut G v).edge)
    (full : Full (cut G v).edge (lanePin x l) c S) (big : 2 * P.space.length = S.length) :
    P.tightRows := by
  apply P.tight_of_links fill _ (P.all_live_of_bad bad)
  intro σ b d ne u m e
  exact P.large_pinned bad rim full big (P.start_mem σ) b d ne m e

theorem Trio.epoch_forest (h : Trio P Q R)
    (bad : ¬DoubleUse G v) (rim : RimLaw (cut G v).edge x)
    (fill : TriangleSpan (cut G v).edge) (r : P.onlyBC Q R fs) : P.tightRows := by
  apply P.half_forest bad rim fill h.full
  simp only [List.length_append]
  have a := r.1.1.1
  have g := r.1.1.2.1
  omega

theorem Trio.three_forests (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) (fill : TriangleSpan (cut G v).edge) :
    (P.onlyBC Q R fs ∧ P.tightRows) ∨ (Q.onlyBC R P fs ∧ Q.tightRows) ∨
      (R.onlyBC P Q fs ∧ R.tightRows) := by
  rcases h.three_BC bad surf fill with t|t|t
  · exact .inl ⟨t,h.epoch_forest bad (surface_rim surf) fill t⟩
  · exact .inr (.inl ⟨t,h.rot.epoch_forest bad (surface_rim surf) fill t⟩)
  exact .inr (.inr ⟨t,h.rot.rot.epoch_forest bad (surface_rim surf) fill t⟩)

end Xinghan.Joint
