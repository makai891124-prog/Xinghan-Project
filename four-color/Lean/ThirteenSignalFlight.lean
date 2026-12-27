import ThirteenSignalApply

/-! 把三段的结论落实到一份任意的合法实现。相邻两个十步窗口不可同时受阻并返回原分组。 -/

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

open Xinghan.Fixed (Stuck5)
open Xinghan.Twin (FirstExit)
variable {d d' : V → Color}

theorem Panel.onColor (P : Panel G v x l f c) (ok : P.legal d) : Panel G v x l f d :=
  ⟨P.wheel,P.finite,ok.1,Twin.chart_of_same P.chart ok.2,P.pair⟩

theorem Panel.orbit_bits (P : Panel G v x l f c) (ok : P.legal d) (ok' : P.legal d')
    (h : mask d' = mask d) : ∃ σ, d' = (P.onColor ok).start σ :=
  (P.onColor ok).space_code ((P.onColor ok).space_spec.mpr
    ⟨⟨ok'.1,fun a q => (ok'.2 a q).trans (ok.2 a q).symm⟩,h⟩)

theorem Panel.five_legal (P : Panel G v x l f c) (ok : P.legal d) (s : Stuck5 G v x f d) :
    P.legal (P.send d) := by
  obtain ⟨g,h⟩ := Fixed.back5_valid P.wheel P.finite ok.1 (Twin.chart_of_same P.chart ok.2) s
  exact ⟨g,fun a z => (h a z).trans (ok.2 a z)⟩

def Panel.bounces (P : Panel G v x l f c) (d : V → Color) :=
  mask (P.send (P.send d)) = mask d

theorem Panel.blocked_pair (P : Panel G v x l f c) (rim : RimLaw (cut G v).edge x)
    (ok : P.legal d) (k : Stuck5 G v x f d) (m : Stuck5 G v x f (P.send d))
    (n : Stuck5 G v x f (P.send (P.send d))) (r : P.bounces d) :
    ¬ P.bounces (P.send d) := by
  intro y
  have ok' := P.five_legal ok k
  have ok'' := P.five_legal ok' m
  have ok''' := P.five_legal ok'' n
  obtain ⟨a,ha⟩ := P.orbit_bits ok ok rfl
  obtain ⟨b,hb⟩ := P.orbit_bits ok' ok' rfl
  obtain ⟨u,hu⟩ := P.orbit_bits ok ok'' r
  obtain ⟨z,hz⟩ := P.orbit_bits ok' ok''' y
  let W : Shuttle (P.onColor ok) (P.onColor ok') :=
    ⟨a,b,u,z,(congrArg P.send ha.symm).trans hb,(congrArg P.send hb.symm).trans hu,
      (congrArg P.send hu.symm).trans hz⟩
  exact W.not_blocked rim
    ⟨(congrArg (Stuck5 G v x f) ha).mp k,(congrArg (Stuck5 G v x f) hb).mp m,
      (congrArg (Stuck5 G v x f) hu).mp n⟩

def Panel.exitWithin (P : Panel G v x l f c) (d : V → Color) :=
  (∃ i, FirstExit G v x f d i) ∨
  (Stuck5 G v x f d ∧ ((∃ i, FirstExit G v x f (P.send d) i) ∨
   (Stuck5 G v x f (P.send d) ∧ ∃ i, FirstExit G v x f (P.send (P.send d)) i)))

theorem Panel.fifteen_exit (P : Panel G v x l f c) (rim : RimLaw (cut G v).edge x)
    (ok : P.legal d) (r : P.bounces d) (y : P.bounces (P.send d)) : P.exitWithin d := by
  by_cases a : Stuck5 G v x f d
  · by_cases b : Stuck5 G v x f (P.send d)
    · exact .inr ⟨a,.inr ⟨b,Twin.first_exit (fun u => P.blocked_pair rim ok a b u r y)⟩⟩
    exact .inr ⟨a,.inl (Twin.first_exit b)⟩
  exact .inl (Twin.first_exit a)

end Xinghan.Joint
