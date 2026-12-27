import ThirteenFanMatch

/-! 正向三格。位置逐一相对，每一端的内部两格也相对。 -/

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


def TwoInks (v i k : Ink) := (i = A ∧ k = v) ∨ (i = v ∧ k = A)

structure ThreeInks (v y a b z i k : Ink) : Prop where
  left : TwoInks v a b
  right : TwoInks v i k
  start : TwoInks v y z
  near : TwoInks v a i
  far : TwoInks v b k

theorem Panel.read_different (P : Panel G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (l : P.constant_neighbor u a A) (r : P.constant_neighbor z b A)
    (k : P.differentRoots σ τ a b) : TwoInks D (P.history σ a 1) (P.history τ b 1) := by
  rcases k with ⟨p,q⟩|⟨p,q⟩
  · exact .inl ⟨(P.ac_one hs (l.2 _)).mp p,P.miss_one ht (r.2 _) q⟩
  exact .inr ⟨P.miss_one hs (l.2 _) p,(P.ac_one ht (r.2 _)).mp q⟩

theorem Panel.read_first_three (P : Panel G v x l f c) (all : P.allCross)
    (pair : P.onlyEdge σ τ u z) (hs : P.live σ) (ht : P.live τ)
    (uz : (cut G v).edge u z)
    (k : P.fixedSix u z y d a w b e) (other : P.fixedSix z u y i₁ i₂ i₃ i₄ e)
    (l : P.pivot σ u) (r : P.pivot τ z) :
    ThreeInks D (P.history σ y 1) (P.history σ a 1) (P.history σ b 1)
      (P.history τ y 1) (P.history τ i₂ 1) (P.history τ i₄ 1) := by
  obtain ⟨x₁,x₂,m₁,m₂,m₃⟩ := P.fan_roots all pair hs ht uz k other l r
  exact ⟨P.opposed_read hs k.aA k.bA x₁,P.opposed_read ht other.aA other.bA x₂,
    P.read_different hs ht k.yA other.yA m₁,P.read_different hs ht k.aA other.aA m₂,
    P.read_different hs ht k.bA other.bA m₃⟩

def LinkedReading (i k : Ink) := (i = A ∧ k = A) ∨ (i = D ∧ k = B)

theorem TwoInks.change {a b i j : Ink} (t : TwoInks D a b)
    (p : LinkedReading a i) (q : LinkedReading b j) : TwoInks B i j := by
  unfold TwoInks LinkedReading at *
  grind only

theorem ThreeInks.change {y a b z i k e d w h l n : Ink} (t : ThreeInks D y a b z i k)
    (m : LinkedReading y e) (p : LinkedReading a w) (q : LinkedReading b d)
    (s : LinkedReading z h) (r : LinkedReading i n) (v : LinkedReading k l) :
    ThreeInks B e w d h n l :=
  ⟨t.left.change p q,t.right.change r v,t.start.change m s,t.near.change p r,t.far.change q v⟩

end Xinghan.Joint
