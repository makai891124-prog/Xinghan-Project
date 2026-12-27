import ThirteenStarBridge

/-! 只交换单边的颜色。任意一条旧 AC 路只要绕过失去的 C 点就仍可使用。 -/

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


def Panel.onlyEdge (P : Panel G v x l f c) (σ τ : Bits G v x l c) (u z : V) :=
  P.start σ u = f B ∧ P.start σ z = f C ∧ P.start τ u = f C ∧ P.start τ z = f B ∧
  (∀ w, P.start σ w ≠ P.start τ w ↔ w = u ∨ w = z)

theorem Panel.only_reverse (P : Panel G v x l f c) (k : P.onlyEdge σ τ u z) :
    P.onlyEdge τ σ z u := by
  refine ⟨k.2.2.2.1,k.2.2.1,k.2.1,k.1,?_⟩
  intro w
  rw [ne_comm,k.2.2.2.2 w,or_comm]

theorem Panel.gain_at (P : Panel G v x l f c) (k : P.onlyEdge σ τ u z)
    (ac : Two (P.start σ) (f A) (f C) a) (off : a ≠ z) :
    Two (P.start τ) (f A) (f C) a := by
  have same : P.start σ a = P.start τ a := by
    apply byContradiction
    intro n
    have h := ((k.2.2.2.2 _).mp n).resolve_right off
    subst a
    exact P.ac_bd_disjoint ac (.inl k.1)
  rwa [Kempe.Two,← same]

theorem Panel.via_neighbor (P : Panel G v x l f c)
    {y : V} (init : P.start σ u = f C)
    (ea : P.constant_neighbor u a A) (eb : P.constant_neighbor u b A)
    (path : P.acWay σ y a) : P.acWay σ y b :=
  ((Walk.step path (.inl ea.1) (.inr init)).step (.inr eb.1) (.inl (eb.2 σ)))

theorem Panel.ac_extend (P : Panel G v x l f c) (k : P.onlyEdge σ τ u z)
    (common : P.constant_neighbor z a A) {y : V}
    (no : ¬ P.acWay σ y a) (path : P.acWay σ y b) :
    P.acWay τ y b := by
  refine Fixed.stay_inside path ?_
  intro d link
  apply P.gain_at k link.ends
  rintro rfl
  exact no (link.step (.inr common.1) (.inl (common.2 σ)))

theorem Panel.ac_crosses (P : Panel G v x l f c) (k : P.onlyEdge σ τ u z)
    (cut : P.pivot σ u) (left : P.constant_neighbor u a A)
    (right : P.constant_neighbor z a A) :
    (¬ P.acWay σ (x p) a → P.acWay τ (x p) a) ∧
    (¬ P.acWay σ (x s) a → P.acWay τ (x s) a) := by
  obtain ⟨⟨b,d,mb,md,l,r⟩,_⟩ := cut
  exact ⟨fun no => P.via_neighbor k.2.2.1 mb left (P.ac_extend k right no l),
    fun no => P.via_neighbor k.2.2.1 md left (P.ac_extend k right no r)⟩

theorem Panel.ac_swap_roots (P : Panel G v x l f c) (k : P.onlyEdge σ τ u z)
    (h : P.live σ) (g : P.live τ) (cut : P.pivot σ u)
    (left : P.constant_neighbor u a A) (right : P.constant_neighbor z a A) :
    (P.acWay σ (x p) a ∧ P.acWay τ (x s) a) ∨
    (P.acWay σ (x s) a ∧ P.acWay τ (x p) a) := by
  have c := P.ac_crosses k cut left right
  by_cases n : P.acWay σ (x p) a
  · exact .inl ⟨n,c.2 (P.roots_apart h n)⟩
  have y := c.1 n
  exact .inr ⟨byContradiction fun no => P.roots_apart g y (c.2 no),y⟩

end Xinghan.Joint
