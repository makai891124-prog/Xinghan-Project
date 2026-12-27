import ThirteenFanCut
import ThirteenReverseSwitch

/-! 从公共 A 第三点起到公共 D 第三点止，记录一端的六邻点。 -/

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


structure OuterSix (E : V → V → Prop) (z y d a w b e : V) : Prop where
  nd : [y,d,a,w,b,e].Nodup
  zy : E z y
  yd : E y d
  da : E d a
  aw : E a w
  wb : E w b
  be : E b e
  ez : E e z

theorem OuterSix.rev {E : V → V → Prop} (sym : ∀ {a b}, E a b → E b a)
    (f : OuterSix E z y d a w b e) : OuterSix E z e b w a d y := by
  have nd := (List.reverse_perm _).nodup_iff.mpr f.nd
  exact ⟨nd,sym f.ez,sym f.be,sym f.wb,sym f.aw,sym f.da,sym f.yd,sym f.zy⟩

structure Panel.fixedSix (P : Panel G v x l f c) (u z y d a w b e : V) : Prop where
  rim : OuterSix (cut G v).edge z y d a w b e
  yA : P.constant_neighbor u y A
  dD : P.constant_neighbor u d D
  aA : P.constant_neighbor u a A
  wD : P.constant_neighbor u w D
  bA : P.constant_neighbor u b A
  eD : P.constant_neighbor u e D
  cover : ∀ i, (cut G v).edge i u → (P.frame i).ad → i ∈ [y,d,a,w,b,e]

theorem Panel.fixed_outer (P : Panel G v x l f c) {k : Ink}
    (h : P.constant_neighbor u a k) (ad : k = A ∨ k = D) : (P.frame a).ad := by
  apply P.frame_ad.mpr
  intro eq
  have r := h.2 (fun _ => false)
  rcases P.bc_two eq (fun _ => false) with x|x <;> rcases ad with rfl|rfl <;>
    exact nomatch P.chart.separate (r.symm.trans x)

theorem Panel.fixedSix.where_a (k : P.fixedSix u z y d a w b e)
    (h : P.constant_neighbor u m A) : m = y ∨ m = a ∨ m = b := by
  have n {o : V} (t : P.constant_neighbor u o D) : m ≠ o := by
    intro eq
    subst o
    exact nomatch P.chart.separate ((h.2 (fun _ => false)).symm.trans (t.2 _))
  have m' := k.cover m h.1 (P.fixed_outer h (.inl rfl))
  simpa [n k.dD,n k.wD,n k.eD] using m'

theorem Panel.fixedSix.where_d (k : P.fixedSix u z y d a w b e)
    (h : P.constant_neighbor u m D) : m = d ∨ m = w ∨ m = e := by
  have n {o : V} (t : P.constant_neighbor u o A) : m ≠ o := by
    intro eq
    subst o
    exact nomatch P.chart.separate ((h.2 (fun _ => false)).symm.trans (t.2 _))
  have m' := k.cover m h.1 (P.fixed_outer h (.inr rfl))
  simpa [n k.yA,n k.aA,n k.bA] using m'

end Xinghan.Joint
