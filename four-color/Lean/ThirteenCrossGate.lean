import ThirteenCrossMeet

/-! 大块中任意一个 BC 自由位。B 点的两个同色外邻点在翻后必经原 C 侧，不能只在分量外改道。 -/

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

theorem Panel.fork_through (P : Panel G v x l f c)
    (t : P.tightRows) (g : P.groupBC j) (m : P.tint j σ B u)
    (e : (cut G v).edge u a) (h : (cut G v).edge u b) (ab : a ≠ b)
    {L : Ink} (ad : L = A ∨ L = D)
    (ca : P.start σ a = f L) (cb : P.start σ b = f L) :
    mustMeet (cut G v) (P.start (toggleAt j σ)) (f B) (f L) (P.tint j σ C) a b := by
  have ch := has_palette P.chart P.pair
  have diff : (f B).1 ≠ (f L).1 := by
    rcases ad with rfl|rfl
    · exact ch.apart.symm
    exact fun t => ch.apart (ch.rest.trans t.symm)
  have changed (y) : P.start σ y ≠ P.start (toggleAt j σ) y ↔ P.onBit j y :=
    P.flip_at_tag σ j y
  have first (y) (m : P.onBit j y) : (P.start σ y).1 = (f B).1 :=
    P.frame_bc.mp (g y m)
  have w := force_meet P.finite (t.2 σ).2.2.2 e h ab m.2 ca cb diff
    (d₂ := P.start (toggleAt j σ)) rfl ((changed u).mpr m.1)
    ((t.2 (toggleAt j σ)).1.ad_neighbors L ad) changed first
  refine ⟨w.1,?_⟩
  intro U p
  obtain ⟨y,my,bit,eq⟩ := w.2 _ p
  exact ⟨y,my,bit,(P.bit_two g σ y bit).resolve_left
    (fun a => (changed y).mpr bit (a.trans eq.symm))⟩

theorem Panel.fork_contact (P : Panel G v x l f c)
    (t : P.tightRows) (g : P.groupBC j) (m : P.tint j σ B u)
    (e : (cut G v).edge u a) (h : (cut G v).edge u b) (ab : a ≠ b)
    {L : Ink} (ad : L = A ∨ L = D)
    (ca : P.start σ a = f L) (cb : P.start σ b = f L) :
    ∃ z, P.tint j σ C z ∧ z ≠ u := by
  have w := P.fork_through t g m e h ab ad ca cb
  obtain ⟨z,_,mz⟩ := w.2 (fun _ => True) (Fixed.stay_inside w.1 fun _ q => ⟨trivial,q.ends⟩)
  exact ⟨z,mz,fun k => (has_palette P.chart P.pair).bc
    (m.2.symm.trans ((congrArg (P.start σ) k.symm).trans mz.2))⟩

end Xinghan.Joint
